"""Select all real verifier tests without losing the per-backend switches."""
import os

if os.environ.get("RUN_DOCKER_ALL") == "1":
    for suite in ("ENGINE", "MODULES", "TACTICS", "DUAL_EXIT", "DECISIONS",
                  "COQ_PROFILE", "ERROR_MATERIALS", "ORACLE", "LEAN", "NUMERIC"):
        os.environ[f"RUN_DOCKER_{suite}"] = "1"
