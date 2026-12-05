import CertPhysicalTrajectory
import CertControllerPanels

namespace ICML.Cert.Physical.K256
private theorem panel0 : Covers 11 coeff 262144 1024 5104 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p1024_1024 p1024_5104 p5104_5104
private theorem panel1 : Covers 11 coeff 262144 5104 9184 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p5104_5104 p5104_9184 p9184_9184
private theorem panel2 : Covers 11 coeff 262144 9184 17344 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p9184_9184 p9184_17344 p17344_17344
private theorem panel3 : Covers 11 coeff 262144 17344 21424 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p17344_17344 p17344_21424 p21424_21424
private theorem panel4 : Covers 11 coeff 262144 21424 25504 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p21424_21424 p21424_25504 p25504_25504
private theorem panel5 : Covers 11 coeff 262144 25504 27544 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p25504_25504 p25504_27544 p27544_27544
private theorem panel6 : Covers 11 coeff 262144 27544 29584 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p27544_27544 p27544_29584 p29584_29584
private theorem panel7 : Covers 11 coeff 262144 29584 31624 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p29584_29584 p29584_31624 p31624_31624
private theorem panel8 : Covers 11 coeff 262144 31624 32644 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p31624_31624 p31624_32644 p32644_32644
private theorem panel9 : Covers 11 coeff 262144 32644 33154 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p32644_32644 p32644_33154 p33154_33154
private theorem panel10 : Covers 11 coeff 262144 33154 33664 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p33154_33154 p33154_33664 p33664_33664
private theorem panel11 : Covers 11 coeff 262144 33664 33919 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p33664_33664 p33664_33919 p33919_33919
private theorem panel12 : Covers 11 coeff 262144 33919 34174 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p33919_33919 p33919_34174 p34174_34174
private theorem panel13 : Covers 11 coeff 262144 34174 34429 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p34174_34174 p34174_34429 p34429_34429
private theorem panel14 : Covers 11 coeff 262144 34429 34684 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p34429_34429 p34429_34684 p34684_34684
private theorem panel15 : Covers 11 coeff 262144 34684 35194 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p34684_34684 p34684_35194 p35194_35194
private theorem panel16 : Covers 11 coeff 262144 35194 35704 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p35194_35194 p35194_35704 p35704_35704
private theorem panel17 : Covers 11 coeff 262144 35704 36724 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p35704_35704 p35704_36724 p36724_36724
private theorem panel18 : Covers 11 coeff 262144 36724 37744 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p36724_36724 p36724_37744 p37744_37744
private theorem panel19 : Covers 11 coeff 262144 37744 39784 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p37744_37744 p37744_39784 p39784_39784
private theorem panel20 : Covers 11 coeff 262144 39784 41824 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p39784_39784 p39784_41824 p41824_41824
private theorem panel21 : Covers 11 coeff 262144 41824 49984 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p41824_41824 p41824_49984 p49984_49984
private theorem panel22 : Covers 11 coeff 262144 49984 66304 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p49984_49984 p49984_66304 p66304_66304
private theorem panel23 : Covers 11 coeff 262144 66304 82624 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p66304_66304 p66304_82624 p82624_82624
private theorem panel24 : Covers 11 coeff 262144 82624 90784 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p82624_82624 p82624_90784 p90784_90784
private theorem panel25 : Covers 11 coeff 262144 90784 92824 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p90784_90784 p90784_92824 p92824_92824
private theorem panel26 : Covers 11 coeff 262144 92824 94864 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p92824_92824 p92824_94864 p94864_94864
private theorem panel27 : Covers 11 coeff 262144 94864 96904 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p94864_94864 p94864_96904 p96904_96904
private theorem panel28 : Covers 11 coeff 262144 96904 98944 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p96904_96904 p96904_98944 p98944_98944
private theorem panel29 : Covers 11 coeff 262144 98944 107104 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p98944_98944 p98944_107104 p107104_107104
private theorem panel30 : Covers 11 coeff 262144 107104 115264 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p107104_107104 p107104_115264 p115264_115264
private theorem panel31 : Covers 11 coeff 262144 115264 131584 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p115264_115264 p115264_131584 p131584_131584
private theorem panel32 : Covers 11 coeff 262144 131584 147904 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p131584_131584 p131584_147904 p147904_147904
private theorem panel33 : Covers 11 coeff 262144 147904 164224 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p147904_147904 p147904_164224 p164224_164224
private theorem panel34 : Covers 11 coeff 262144 164224 168304 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p164224_164224 p164224_168304 p168304_168304
private theorem panel35 : Covers 11 coeff 262144 168304 172384 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p168304_168304 p168304_172384 p172384_172384
private theorem panel36 : Covers 11 coeff 262144 172384 180544 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p172384_172384 p172384_180544 p180544_180544
private theorem panel37 : Covers 11 coeff 262144 180544 196864 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p180544_180544 p180544_196864 p196864_196864
private theorem panel38 : Covers 11 coeff 262144 196864 229504 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p196864_196864 p196864_229504 p229504_229504
private theorem panel39 : Covers 11 coeff 262144 229504 245824 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p229504_229504 p229504_245824 p245824_245824
private theorem panel40 : Covers 11 coeff 262144 245824 262144 :=
  coverPanel _ _ _ _ _ (by decide) (by decide) p245824_245824 p245824_262144 p262144_262144
theorem all_panels : Covers 11 coeff 262144 1024 262144 :=
  (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin panel0 panel1) (coverJoin panel2 (coverJoin panel3 panel4))) (coverJoin (coverJoin panel5 panel6) (coverJoin panel7 (coverJoin panel8 panel9)))) (coverJoin (coverJoin (coverJoin panel10 panel11) (coverJoin panel12 (coverJoin panel13 panel14))) (coverJoin (coverJoin panel15 panel16) (coverJoin panel17 (coverJoin panel18 panel19))))) (coverJoin (coverJoin (coverJoin (coverJoin panel20 panel21) (coverJoin panel22 (coverJoin panel23 panel24))) (coverJoin (coverJoin panel25 panel26) (coverJoin panel27 (coverJoin panel28 panel29)))) (coverJoin (coverJoin (coverJoin panel30 panel31) (coverJoin panel32 (coverJoin panel33 panel34))) (coverJoin (coverJoin panel35 (coverJoin panel36 panel37)) (coverJoin panel38 (coverJoin panel39 panel40))))))
theorem physical_separator (z : ℝ) (lo : 1/(256:ℝ) ≤ z) (hi : z ≤ 1)
    (v : Fin 11 → ℝ) : 0 ≤ evaluate (coefficients ctrl) z v := by
  rw [checked_data]
  change 0 ≤ evaluate (coeff.1.map (·.map (common * ·)), coeff.2.1.map (·.map (common * ·)), coeff.2.2.map (·.map (common * ·))) z v
  rw [scaled_evaluate]
  apply mul_nonneg (by exact_mod_cast (show (0:Int) ≤ common by decide))
  apply all_panels z _ _ v <;> push_cast <;> linarith

theorem scalar_guarantee :
    FiniteHorizon.Dynamic.PhysicalScalar 10 (1/256) 1 (1/2) factor W outputWeight supplyWeight :=
  controller_scalar physical_separator

open FiniteHorizon.Dynamic
open scoped InnerProductSpace

/-- The stated ten physical queries contract squared distance strictly, in any
finite-dimensional real inner-product space, even with changing relative errors. -/
theorem ten_query_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (hs : A.IsSymmetric)
    (hb : ∀ x, (1/256:ℝ)*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ 1*‖x‖^2)
    (start minimizer : V) (oracle : Reporter V)
    (reports : ∀ j < 10, let d := physicalRun W start oracle j
      let x := start + weightedPrefix (W j) d j
      ‖oracle j d x - A (x-minimizer)‖^2 ≤ (1/2:ℝ)^2 * ‖A (x-minimizer)‖^2) :
    ‖start + weightedPrefix outputWeight (physicalRun W start oracle 10) 10 - minimizer‖^2
      ≤ factor * ‖start-minimizer‖^2 :=
  physical_dynamic_bound A 10 (1/256) 1 (1/2) factor W outputWeight supplyWeight
    hs hb supply_nonneg scalar_guarantee start minimizer oracle reports

end ICML.Cert.Physical.K256
