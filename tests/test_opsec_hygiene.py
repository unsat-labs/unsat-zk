"""Automated OpSec Hygiene & Leak Prevention Gate for ``unsat-zk``.

Walks every file in the standalone repository (excluding ``.git``, ``.venv``,
``__pycache__``, ``.pytest_cache``, and ``*.egg-info``) and fails immediately
if any forbidden private infrastructure string, personal identifier, host path,
secret variable name, or macOS AppleDouble ``._*`` sidecar file is present.
"""

from __future__ import annotations

from pathlib import Path
import subprocess

REPO_ROOT = Path(__file__).resolve().parents[1]

_EXCLUDED_DIRS = frozenset({
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
})

# Assembled from fragments so this test file itself contains zero plaintext private strings.
_FORBIDDEN_PATTERNS: tuple[str, ...] = (
    ".".join(("213", "199", "")),
    "".join(("con", "tabo")),
    "".join(("vmd", "195275")),
    "".join(("trai", "der")),
    "_".join(("whale", "watcher")),
    "_".join(("contest", "watcher")),
    "".join(("tele", "gram")),
    "".join(("hacken", "proof")),
    "".join(("immun", "efi")),
    "".join(("moj", "taba")),
    "/" + "Users" + "/",
    "/" + "Volumes" + "/",
    "".join(("Crucial", "_X10")),
    "/" + "home" + "/" + "deploy",
    "".join(("poly", "ester")),
    "_".join(("GITHUB", "TOK" + "EN")),
    "_".join(("BOT", "TOK" + "EN")),
)

_FORBIDDEN_CASE_SENSITIVE: tuple[str, ...] = (
    "_".join(("API", "TOK" + "EN")),
    "_".join(("AUTH", "TOK" + "EN")),
    "_".join(("ACCESS", "TOK" + "EN")),
    "_".join(("FIREBASE", "TOK" + "EN")),
    "TOK" + "EN=",
)


def _iter_repo_files(root: Path):
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(root).parts
        if any(part in _EXCLUDED_DIRS or part.endswith(".egg-info") for part in rel_parts):
            continue
        yield p


def test_no_appledouble_sidecar_files() -> None:
    """Fail if any macOS AppleDouble ``._*`` metadata files exist in the repo."""
    sidecars = [
        p.relative_to(REPO_ROOT).as_posix()
        for p in _iter_repo_files(REPO_ROOT)
        if p.name.startswith("._")
    ]
    assert sidecars == [], f"Unexpected AppleDouble sidecar file(s) found: {sidecars}"


def test_zero_private_string_leaks_across_entire_repository() -> None:
    """Ensure zero private infrastructure, identity, or credential tokens leak in files or git log."""
    leaks: list[str] = []
    lowered_forbidden = [(pat, pat.lower()) for pat in _FORBIDDEN_PATTERNS]

    for fp in _iter_repo_files(REPO_ROOT):
        rel = fp.relative_to(REPO_ROOT).as_posix()
        raw = fp.read_bytes()
        text = raw.decode("utf-8", errors="ignore")
        text_lower = text.lower()
        for orig_pat, pat_low in lowered_forbidden:
            if pat_low in text_lower:
                leaks.append(f"{rel} matched forbidden token ({len(orig_pat)} chars)")
        for pat_cs in _FORBIDDEN_CASE_SENSITIVE:
            if pat_cs in text:
                leaks.append(f"{rel} matched case-sensitive forbidden token ({len(pat_cs)} chars)")

    git_dir = REPO_ROOT / ".git"
    if git_dir.is_dir():
        log_proc = subprocess.run(
            ["git", "log", "--all", "--format=%an <%ae> | %cn <%ce> | %s | %b"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if log_proc.returncode == 0 and log_proc.stdout.strip():
            log_text = log_proc.stdout
            log_lower = log_text.lower()
            for orig_pat, pat_low in lowered_forbidden:
                if pat_low in log_lower:
                    leaks.append(f"git log matched forbidden token ({len(orig_pat)} chars)")
            for pat_cs in _FORBIDDEN_CASE_SENSITIVE:
                if pat_cs in log_text:
                    leaks.append(f"git log matched case-sensitive forbidden token ({len(pat_cs)} chars)")

    assert leaks == [], f"OpSec hygiene violation(s) detected: {leaks}"
