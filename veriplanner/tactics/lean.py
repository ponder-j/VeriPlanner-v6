"""Proof bodies for a frozen Lean declaration. Heuristics live here, outside lowering."""

from .lean_lemmas import checked_facts


def _bitvector(statement, recipe=None):
    hints = checked_facts(statement, recipe)
    proof = []
    if statement.fields or hints:
        locals_ = statement.locals
        if locals_:
            proof.append("intro " + " ".join(locals_))
        # Prove the arithmetic equalities before bit-blasting the remaining
        # control flow and definedness obligations.
        for i, (prop, lemma) in enumerate(hints):
            proof.append(f"have divEq{i} : {prop} := {lemma}")
        for i, prop in enumerate(list(dict.fromkeys(statement.fields))[:4]):
            proof.append(f"all_goals by_cases field{i} : {prop}")
        if locals_ and statement.fields:
            proof.append("all_goals dsimp only [" + ", ".join(locals_) + "] at *")
        proof.append("all_goals simp only [*, ite_true, ite_false] <;> bv_decide")
    else:
        proof.append("bv_decide")
    return "".join("  " + line + "\n" for line in proof)


def _real_tactics(statement, goal):
    cuts = {2 * n for n in statement.numerals if 0 <= n <= 4096}
    # Numeral casts are reduced before matching the general-purpose lemmas.
    tactics = []
    if r"\atan" in goal.normal_post:
        for lemma in ("arctan_pos_tail", "arctan_neg_tail"):
            tactics.append(
                f"refine ({lemma} (by linarith)).trans ?_ <;> "
                "apply (div_le_iff₀ (by linarith)).2 <;> linarith"
            )
    if r"\tanh" in goal.normal_post:
        for n in sorted(cuts, reverse=True):
            for side in ("pos", "neg"):
                tactics.append(f"apply tanh_{side}_tail_of_pow {n} <;> norm_num <;> linarith")
    if r"\exp" in goal.normal_post:
        tactics.append("apply exp_scaling_identity")
    if r"\log" in goal.normal_post:
        tactics.append("apply log_scaling_identity <;> linarith")
    if r"\abs" in goal.normal_post:
        tactics.extend(
            ["apply rel_error_compose <;> assumption", "apply odd_symmetry_transfer <;> assumption"]
        )
    tactics.append(
        "simp only [Real.sin_neg, Real.cos_neg, Real.arctan_neg, Real.tanh_neg, "
        "Real.sinh_neg, Real.cosh_neg, abs_neg] at * <;> first | assumption | ring"
    )
    if r"\atan" in goal.normal_post or r"\tanh" in goal.normal_post:
        tactics.extend(
            f"apply {f}_{s}_tail <;> linarith" for f in ("arctan", "tanh") for s in ("pos", "neg")
        )
    tactics += [
        "assumption",
        "rfl",
        "ring",
        "positivity",
        "linarith",
        "nlinarith",
        "grind",
        "field_simp <;> ring",
    ]
    return tactics


def render_lean(statement, goal, mode, recipe=None):
    """The proof always follows the canonical declaration, including all side conditions."""
    prefix = statement.declaration + " := by\n"
    if recipe:
        prefix += f"  -- {recipe.stamp}\n"
    if mode == "bv":
        if recipe is None or recipe.lemma is not None:
            return prefix + _bitvector(statement, recipe)
        return prefix + "  first\n" + "".join(f"    | ({t}) <;> done\n" for t in recipe.steps)
    tactics = recipe.steps if recipe else _real_tactics(statement, goal)
    return (
        prefix + "  intros\n  try norm_num at *\n"
        "  all_goals repeat' apply And.intro\n  all_goals intros\n  all_goals first\n"
        + "".join(f"    | ({t}) <;> done\n" for t in tactics)
    )
