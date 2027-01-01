from math import exp, log, pi

SM = (41/10, -19/6, -7)
MSSM = (33/5, 1, -3)
MZ = 91.1876


def predict(slopes, threshold):
    low = log(threshold/MZ)/(2*pi)
    a = 127.951*0.6*(1-0.23122) - SM[0]*low
    b = 127.951*0.23122 - SM[1]*low
    t = (a-b)/(slopes[0]-slopes[1])
    inverse = a + (slopes[2]-slopes[0])*t + SM[2]*low
    return threshold*exp(2*pi*t), 1/inverse


def run():
    for name, slopes, threshold in [('SM', SM, MZ), ('MSSM', MSSM, MZ),
                                    ('MSSM_2TeV', MSSM, 2000)]:
        scale, alpha = predict(slopes, threshold)
        yield dict(model=name, scale_GeV=round(scale), alpha=round(alpha, 8),
                   within_band=abs(alpha-0.1179) <= 0.0009)
