import CertCore

namespace ICML.Cert

def dot (n : Nat) (f : Nat → Int) : Int := ((List.range n).map f).sum
def times (n k m : Nat) (a b : Mat) : Mat :=
  build n m fun i j => dot k fun t => entry a i t * entry b t j
def tr (n m : Nat) (a : Mat) : Mat := build m n fun i j => entry a j i
def congr (n k : Nat) (a p : Mat) : Mat :=
  times n k n (times n k k a p) (tr n k a)
def kr (i j : Nat) : Int := if i = j then 1 else 0

/-- Clearing a single positive denominator in each of H₀,H₁,H₂
    gives the same denominator. The basis multiplication matrix has denominator md. -/
structure Lower where
  n : Nat
  k : Nat
  dn : Nat
  dd : Nat
  md : Nat
  hd : Nat
  m : Mat
  h0 : Mat
  h1 : Mat
  h2 : Mat

def block (x : Lower) : Mat := build (2*x.n) (2*x.n) fun i j =>
  entry (if i < x.n then (if j < x.n then x.h0 else x.h1)
    else (if j < x.n then x.h1 else x.h2)) (i % x.n) (j % x.n)

def localizer (x : Lower) : Mat := build x.n x.n fun i j =>
  ((x.k : Int) + 1) * entry x.h1 i j - x.k * entry x.h2 i j - entry x.h0 i j

def minusSupply (x : Lower) : Mat :=
  let t := x.n - 1
  let mt := tr x.n t x.m
  let mm := congr t x.n mt x.h0
  let ms := times t x.n x.n mt x.h1
  let ed := (x.dd : Int)^2
  build t t fun i j => - ed * entry mm i j +
    ed * x.md * (entry ms i j + entry ms j i) -
    (ed - (x.dn : Int)^2) * (x.md : Int)^2 * entry x.h2 i j

/-- Rational constants are stored as (integer numerator, positive denominator). -/
structure Upper where
  n : Nat
  k : Nat
  dn : Nat
  dd : Nat
  md : Nat
  pd : Nat
  qd : Nat
  m : Mat
  p : Mat
  q : Array Int
  margin : Int × Nat
  alpha : Int × Nat
  beta : Int × Nat

def Upper.qi (x : Upper) (i : Nat) := x.q[i]?.getD 0

/-- Numerators of the three coefficients of the tightened separator
 V(λ) - margin I - (α/2)eeᵀ - (β/2)qqᵀ, sharing one positive denominator. -/
def coefficientScale (x : Upper) : Int :=
  2 * (x.md : Int)^2 * (x.dd : Int)^2 * x.pd * (x.qd : Int)^2 *
    x.margin.2 * x.alpha.2 * x.beta.2

def symbolCoeffs (x : Upper) : Mat × Mat × Mat :=
  let t := x.n - 1
  let d := coefficientScale x
  let mp := times x.n t t x.m x.p
  let mpm := times x.n t x.n mp (tr x.n t x.m)
  let a := build x.n x.n fun i j =>
    (d / x.qd) * (kr i 0 * x.qi j + kr j 0 * x.qi i) +
    (d / ((x.md : Int)^2 * x.pd)) * entry mpm i j -
    (d / x.margin.2) * x.margin.1 * kr i j -
    (d / (2 * (x.alpha.2 : Int))) * x.alpha.1 * kr i 0 * kr j 0 -
    (d / (2 * (x.beta.2 : Int) * (x.qd : Int)^2)) * x.beta.1 * x.qi i * x.qi j
  let b := build x.n x.n fun i j =>
    -(d / ((x.md : Int) * x.pd)) * (entry mp i j + entry mp j i)
  let c := build x.n x.n fun i j =>
    (d / ((x.dd : Int)^2 * x.pd)) * ((x.dd : Int)^2 - (x.dn : Int)^2) * entry x.p i j
  (a,b,c)

/-- Polarization of a quadratic matrix polynomial at x/s and y/s, scaled by 2s². -/
def polar (n : Nat) (c : Mat × Mat × Mat) (s x y : Int) : Mat :=
  build n n fun i j => 2*s^2 * entry c.1 i j + s*(x+y)*entry c.2.1 i j +
    2*x*y*entry c.2.2 i j

end ICML.Cert
