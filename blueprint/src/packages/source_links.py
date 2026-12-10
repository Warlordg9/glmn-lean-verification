"""Link the blueprint's Lean buttons directly to declarations in this repository."""
import re
from pathlib import Path
from functools import lru_cache


@lru_cache(maxsize=None)
def declaration_url(repo, declaration):
    module, _, short_name = declaration.partition(".")
    source = Path(__file__).resolve().parents[3] / "lean" / f"{module}.lean"
    pattern = re.compile(
        r"^\s*(?:(?:noncomputable|protected)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev)"
        r"\s+(?:[\w.]+\.)?" + re.escape(short_name.split(".")[-1]) + r"(?=$|\s|[:({])"
    )
    lines = [i for i, line in enumerate(source.read_text().splitlines(), 1) if pattern.search(line)]
    if len(lines) != 1:
        raise ValueError(f"Expected a unique source line for {declaration}, found {lines}")
    return f"{repo}/blob/main/lean/{module}.lean#L{lines[0]}"


def ProcessOptions(options, document):
    def link_declarations():
        repo = document.userdata["project_github"]
        for graph in document.userdata["dep_graph"]["graphs"].values():
            for node in graph.nodes:
                node.userdata["lean_urls"] = [
                    (name, declaration_url(repo, name))
                    for name in node.userdata.get("leandecls", [])
                ]

    # leanblueprint populates the declarations and its default doc-gen URLs at 150.
    document.addPostParseCallbacks(151, link_declarations)
