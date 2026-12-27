"""Adversarial input tests for audit_five_six.py.

Run with the linked project's examples/host23.json:
    python3 -B test_audit_five_six.py /path/to/host23.json
"""

import argparse
import copy
import json
from pathlib import Path

from audit_five_six import check


def main(path):
    source = json.loads(path.read_text(encoding="utf-8"))
    check(source)
    mutations = {
        "duplicate red edge": lambda d: d["red"].append(d["red"][0]),
        "duplicate blue edge": lambda d: d["blue"].append(d["blue"][0]),
        "red-blue overlap": lambda d: d["blue"].append(d["red"][0]),
        "deleted host edge": lambda d: d["blue"].pop(),
        "deleted red witness": lambda d: d["red"].pop(),
    }
    for label, mutate in mutations.items():
        altered = copy.deepcopy(source)
        mutate(altered)
        try:
            check(altered)
        except (ValueError, KeyError, TypeError):
            print("REJECTED", label)
        else:
            raise AssertionError("checker accepted " + label)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("host_json", type=Path)
    main(parser.parse_args().host_json)
