"""Estimate a conjugate pair using only the prime powers through 2**16."""
import recover as r


def run():
    r.BITS = 512
    r.Q = 1 << r.BITS
    r.ONE = r.rat(1)
    top, a = 1 << 16, 24
    orders = (36, 72, 100, 120, 128, 132)
    last = max(orders)+3
    logs = r.logarithms(top)
    c = [r.ZERO]*(last+1)
    composite = bytearray(top+1)
    count = 0
    for p in range(2, top+1):
        if composite[p]:
            continue
        for d in range(p*p, top+1, p):
            composite[d] = 1
        d = p
        while d <= top:
            count += 1
            w = r.over(logs[p], d**(a+1))
            v = r.times(logs[d], a)
            for k in range(1,last+1):
                w = r.over(r.mul(w,v), k)
                if k >= min(orders):
                    c[k] = r.add(c[k], w)
            d *= p
    print("prime powers through",top,":",count)
    # Integral bound on omitted terms. Include all positive integers in the bound.
    t = logs[top]
    V = r.times(t,a)
    b = r.over(t,top**a)
    for k in range(1,last+1):
        b = r.over(r.mul(b,V),k)
        if k >= min(orders):
            tail = r.div(b, r.sub(r.rat(a),r.div(r.rat(k+1),t)))
            assert tail[0] >= 0
            c[k] = r.add(c[k], (0, tail[1]))
    # For a=24 even the real pole corresponding to -2 can obscure the pair.
    # Remove ten so the same subtraction is used in both examples.
    for k in range(min(orders),last+1):
        c[k] = r.sub(c[k],r.rat(1,a))
        for h in range(1,11):
            c[k] = r.add(c[k],r.rat(a**k,(a+1+2*h)**(k+1)))
    print("order  real part interval         positive imaginary part interval")
    for k in orders:
        x, y = r.estimate(c,k,a)
        print(k, show(x), show(y))


def show(x, digits=9):
    return '['+r.decimal(x[0]*10**digits//r.Q,digits)+', '+r.decimal(-((-x[1]*10**digits)//r.Q),digits)+']'


if __name__ == '__main__':
    run()
