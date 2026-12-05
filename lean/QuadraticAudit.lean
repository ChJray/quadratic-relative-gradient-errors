import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PaperThreeTheorems

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let mods : Array Name := #[`CertArithmetic, `CertBernstein, `CertController256, `CertControllerPanels, `CertCore, `CertMono256, `CertNine, `CertPhysicalForms, `CertPhysicalMatrices, `CertPhysicalTrajectory, `CertPrimal, `CertPrimal256, `CertReadout, `CertSpan, `CertTen, `ConicSeparation, `CurvatureScaling, `Dynamic, `DynamicAlgebra, `DynamicAnchor, `DynamicAttained, `DynamicCone, `DynamicCoordinates, `DynamicDualSound, `DynamicFixed, `DynamicGames, `DynamicHaar, `DynamicInterpolation, `DynamicIsotropy, `DynamicMixtures, `DynamicMoments, `DynamicPerturbation, `DynamicPhysical, `DynamicRMS, `DynamicRMSGames, `DynamicRMSOptimal, `DynamicRandom, `DynamicReadout, `DynamicReplica, `DynamicResist, `DynamicResistGame, `DynamicResistSpace, `DynamicSeeded, `DynamicSpectral, `DynamicStandard, `DynamicTrace, `DynamicZeroCompact, `DynamicZeroGames, `DynamicZeroLimit, `EqualCurvatureSteps, `FaberBoundaryAtom, `FaberBoundaryCoefficient, `FaberCandidate, `FaberClassical, `FaberCompactLimit, `FaberEnvelope, `FaberExactFourteen, `FaberOperatorKernel, `FaberOperatorMean, `FaberOperatorPolynomial, `FaberRange, `FaberScalar, `FaberSegment, `FaberSharpMaximum, `FaberVerifiedBoundaryLimit, `FaberVerifiedCoefficients, `FaberVerifiedComplexity, `FaberVerifiedContact, `FaberVerifiedEscapeWitness, `FaberVerifiedExterior, `FaberVerifiedLeastBudget, `FaberVerifiedPeak, `FaberVerifiedPeakLimit, `FaberVerifiedPolynomial, `FaberVerifiedPositive, `FaberVerifiedPrimitives, `FaberVerifiedRMTCindex, `FaberVerifiedRMTDefs, `FaberVerifiedRMTDeriv_inj, `FaberVerifiedRMTEtape2, `FaberVerifiedRMTHas_sqrt, `FaberVerifiedRMTHurwitz, `FaberVerifiedRMTMain, `FaberVerifiedRMTMontel, `FaberVerifiedRMTSpaces, `FaberVerifiedRMTTo_mathlib, `FaberVerifiedRMTUniform, `FaberVerifiedRate, `FaberVerifiedRay, `FaberVerifiedRealPolynomial, `FaberVerifiedReality, `FaberVerifiedRemainder, `FaberVerifiedStarlike, `FaberVerifiedSuccessBudget, `FaberVerifiedWalsh, `FaberVerifiedWeakEnvelope, `FirstImprovement, `FreeRandomBall, `FreeRandomBridge, `FreeRandomClosedController, `FreeRandomComplexification, `FreeRandomCoupling, `FreeRandomEnd, `FreeRandomEqualLimit, `FreeRandomEqualLower, `FreeRandomEqualMain, `FreeRandomEqualMoments, `FreeRandomFourteen, `FreeRandomFourteenUniform, `FreeRandomGeometry, `FreeRandomGreen, `FreeRandomInstance, `FreeRandomMain, `FreeRandomPointwise, `FreeRandomPolicy, `FreeRandomRMS, `FreeRandomReveal, `FreeRandomSuccessUpper, `FreeRandomTranscript, `FreeRandomUniformController, `GradedCoordinates, `GradedPrimal, `GreenCornerBound, `GreenCornerGeometry, `GreenPhysicalChart, `GreenSchur, `GreenSegment, `GreenSegmentChart, `GreenTransfer, `GreenUniformBudget, `HaarBall, `HaarBasis, `HaarCompletion, `HaarCoupling, `HaarDisintegration, `HaarFlag, `HaarFrame, `HaarHouseholder, `HaarOrientation, `HaarPath, `HaarProgram, `HaarQuery, `HaarStage, `HaarStart, `HaarStep, `NoiselessExact, `NoiselessRate, `PaperCurve, `PaperFourteenPolicy, `PaperGreenRate, `PaperMain, `PaperThreeTheorems, `Plateau, `PlateauBarrier, `PlateauBarrierCircle, `PlateauBudget, `PlateauCertificate, `PlateauChebyshev, `PlateauCircle, `PlateauClamp, `PlateauComplete, `PlateauCosine, `PlateauDisk, `PlateauEscapeUpper, `PlateauFrontier, `PlateauGames, `PlateauGeometry, `PlateauGreenGame, `PlateauHull, `PlateauJoin, `PlateauNormal, `PlateauNormalGame, `PlateauNormalRate, `PlateauOuterBudget, `PlateauPower, `PlateauQuadrature, `PlateauReal, `PlateauSector, `PlateauSeeded, `PlateauSharp, `PlateauShear, `PlateauWedge, `PolynomialPolicy, `PositiveRate, `PrimalBasisChange, `PrimalBasisMatrices, `Rate, `ResolventBound, `ResolventFilter, `ResolventHull, `ResolventRay, `ResolventRoot, `SDPBridgeAlgorithm, `SDPBridgeAtoms, `SDPBridgeCone, `SDPBridgeDual, `SDPBridgeUpper, `SegmentGames, `SlaterGrid, `SlaterPoint, `VasinLensGeometry, `VasinLensRate, `VasinUniformBudget]
  let env ← getEnv
  let mut names : Array Name := #[]
  for (decl, info) in env.constants do
    if let some i := env.getModuleIdxFor? decl then
      if mods.contains (env.header.moduleNames[i.toNat]!) then
        match info with
        | .thmInfo _ => names := names.push decl
        | .axiomInfo _ => throwError "project declares axiom {decl}"
        | _ => pure ()
  let (_, state) := (((names.forM Lean.CollectAxioms.collect).run env).run {})
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "unapproved transitive axiom {a}"
  if names.isEmpty then throwError "empty local theorem set"
  logInfo m!"AUDIT PASS: {mods.size} local modules, {names.size} theorem declarations, transitive axioms {state.axioms}"
#print axioms ICML.Paper.finite_horizon
#print axioms ICML.Paper.unrestricted_plateau
#print axioms FiniteHorizon.Dynamic.deterministic_unrestricted_minimax
#print axioms FiniteHorizon.Dynamic.finite_budget_span_theorem
#print axioms ICML.NoiselessRate.noiseless_root_factor
#print axioms ICML.PositiveRate.envelope_and_root
#print axioms ICML.PlateauSeeded.sharp_game_values
#print axioms ICML.PlateauSeeded.accuracy_lower_bound
#print axioms FiniteHorizon.Dynamic.deterministic_span_minimax
#print axioms FiniteHorizon.Dynamic.conditional_randomized_span_minimax
#print axioms FiniteHorizon.Dynamic.uniform_conditional_rms_above_primal
#print axioms ICML.FirstImprovement.first_improving_budget
#print axioms ICML.PlateauGames.sharp_game_values
#print axioms ICML.PlateauComplete.sharp_stagnation
#print axioms ICML.PlateauNormalRate.normal_corner_rate
#print axioms ICML.SegmentGames.segment_game_lower
#print axioms ICML.PlateauChebyshev.sharp_upper
#print axioms QuadraticRate.faber_game_envelope
#print axioms QuadraticRate.scaled_resolvent
