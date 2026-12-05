import CertBernstein

namespace ICML.Cert.Physical

/-- All four arrays below use a single decimal denominator. Each query row and
the output row act on the displacement followed by the ten physical reports. -/
structure Controller where
  den : Int
  gainNum : Int
  gainDen : Int
  query : Mat
  out : Array Int
  w : Array Int

def atI (a : Array Int) (i : Nat) : Int := a[i]?.getD 0
def eI (j i : Nat) := kr i j
inductive Form where
  | term (a : Int) (r s : Nat → Int)
  | plus (a b : Form)
  | sum10 (f : Fin 10 → Form)

def Form.coeff : Form → Nat → Nat → Int
  | .term a r s,i,j => a * r i * s j
  | .plus a b,i,j => a.coeff i j + b.coeff i j
  | .sum10 f,i,j => ∑ t, (f t).coeff i j

def forms (x : Controller) : Form × Form × Form :=
  let u := x.den
  let gd := x.gainDen
  let out := atI x.out
  let qi := entry x.query
  let w := atI x.w
  let a := Form.plus (.term (4*u^3*(gd-x.gainNum)) (eI 0) (eI 0)) <|
    .plus (.term (-4*gd*u) out out) <|
      .sum10 fun j => .term (4*gd*u^2*w j) (eI (j+1)) (eI (j+1))
  let b := Form.sum10 fun j =>
    .plus (.term (-4*gd*u*w j) (eI (j+1)) (qi j)) (.term (-4*gd*u*w j) (qi j) (eI (j+1)))
  let c := Form.sum10 fun j => .term (3*gd*w j) (qi j) (qi j)
  (a,b,c)

def coefficients (x : Controller) : Mat × Mat × Mat :=
  let f := forms x
  (build 11 11 f.1.coeff, build 11 11 f.2.1.coeff, build 11 11 f.2.2.coeff)

end ICML.Cert.Physical
