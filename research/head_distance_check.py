"""Check the head-distance simulation on a palindrome recognizer."""

from itertools import product


def transition(state, symbol, cell):
    if state == "push":
        if symbol in "01":
            return "push", symbol, 1, 1
        if symbol == "#":
            return "pop", cell, -1, 1
        return "reject", cell, 0, 0
    if symbol == "_":
        return ("accept" if cell == "_" else "reject"), cell, 0, 0
    if symbol != cell or symbol == "#":
        return "reject", cell, 0, 0
    return "pop", cell, -1, 1


def simulate(word):
    # Each cell has input, work, input-head marker, work-head marker.
    tape = {i: [c, "_", False, False] for i, c in enumerate(word)}

    def cell(i):
        return tape.setdefault(i, ["_", "_", False, False])

    cell(0)[2:] = [True, True]
    p = h = head = moves = steps = distance = 0
    state = "push"

    def walk(destination):
        nonlocal head, moves
        while head != destination:
            head += 1 if head < destination else -1
            moves += 1

    while state not in ("accept", "reject"):
        assert head == h and cell(h)[3]
        distance += abs(p - h)
        work = cell(h)[1]
        walk(p)
        assert cell(p)[2]
        new_state, write, dh, dp = transition(state, cell(p)[0], work)
        if dp:
            cell(p)[2] = False
            walk(p + dp)
            p += dp
            cell(p)[2] = True
        walk(h)
        cell(h)[1] = write
        if dh:
            cell(h)[3] = False
            walk(h + dh)
            h += dh
            cell(h)[3] = True
        state = new_state
        steps += 1
    assert moves <= 2 * distance + 3 * steps
    return state == "accept", steps, moves, distance


if __name__ == "__main__":
    checked = 0
    for length in range(9):
        for letters in product("01#", repeat=length):
            word = "".join(letters)
            parts = word.split("#")
            expected = len(parts) == 2 and parts[0] == parts[1][::-1]
            accepted, _, _, _ = simulate(word)
            assert accepted == expected
            checked += 1
    print(f"{checked} palindrome inputs and movement bounds checked")
