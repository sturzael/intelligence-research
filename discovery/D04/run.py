from forms import observe, samples, search


def run():
    cache = {}
    for k in list(range(-5, 6))*2 + [-6, 6]:
        result = search(observe(k, samples))
        expected = (-k, 1)  # HiddenLaw.conserved, checked before execution
        assert result == [expected]
        hit = k in cache
        if not hit:
            cache[k] = result[0]
        assert cache[k] == expected
        yield dict(k=k, hit=hit, result=cache[k], fresh=169,
                   cached=1 + (0 if hit else 169), formula=1)
