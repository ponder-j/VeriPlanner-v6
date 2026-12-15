"""Compatibility surface for existing finite-domain callers."""
from veriplanner.backends.oracle import audit_oracle, execute_oracle
from veriplanner.frontend.oracle_cil import _normalize_cil_scalars, canonicalize_oracle_source
from veriplanner.kernel.helpers import (
    VerifiedHelperContract,
    _check_helper_links,
    export_verified_helper_contract,
    link_verified_helper_contracts,
)
from veriplanner.translators.domains import (
    TOOL,
    DiscreteDomain,
    ExhaustiveConfig,
    _check_contraction,
    extract_discrete_domain,
)
from veriplanner.translators.literals import _number as _number
from veriplanner.translators.oracle import OracleTask, lower_oracle

__all__ = [
    "TOOL","DiscreteDomain","ExhaustiveConfig","OracleTask","_check_contraction","_normalize_cil_scalars",
    "lower_oracle","extract_discrete_domain","canonicalize_oracle_source","execute_oracle","audit_oracle",
    "VerifiedHelperContract","export_verified_helper_contract","link_verified_helper_contracts","_check_helper_links",
]
