module

public import CoreLean.ParamFieldF

@[expose] public section

/-! # The solution of the triple reads the current on the bonds of its set only

The current `J` enters the map of the fixed point through the pairings `⟨Hν, J⟩` with the lift `H` of the triple
(the potential `Vpot`, the quadratic operator), whose values lie in the fine space of `Z`, supported on the bonds of
`Z`; and the force is the compression of the current to these bonds. So two currents which agree on the bonds of `Z`
give the same solution (`tripleSolCan_congr_source_on`); this is the locality in the second entry used in the proof
of `prop:localised-action`(ii) ("the form `G̃(s)𝐉` [takes] the same values at two admissible quadruples with […] the
same second entry at the interior bonds").
* `pairForm1_congr_right`, `pair1_congr_right`, `AgreeOnBonds`, `space_val_eq_zero`, `space_pair_congr`,
  `space_pair1_congr`, `lift_pair_congr`, `lift_pair1_congr`, `compress_congr`, `quadOp_congr`, `potential_congr`,
  `tripleSolCan_congr_source_on`, `paramField_congr_on`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The pairing reads the second argument where the first does not vanish.** -/
theorem pairForm1_congr_right {n : ℕ} [NeZero n] (a : ℂ) {A J J' : Form1 N n}
    (h : ∀ μ x, A μ x ≠ 0 → J μ x = J' μ x) : pairForm1 a A J = pairForm1 a A J' := by
  rw [pairForm1_apply', pairForm1_apply']
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [wpair_apply, wpair_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A μ x = 0
  · simp [hA]
  · rw [h μ x hA]

/-- **The pairing `pair1` reads the second argument where the first does not vanish.** -/
theorem pair1_congr_right {n : ℕ} [NeZero n] (a : ℂ) {A J J' : Form1 N n}
    (h : ∀ μ x, A μ x ≠ 0 → J μ x = J' μ x) : pair1 a A J = pair1 a A J' := by
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A μ x = 0
  · simp [hA]
  · rw [h μ x hA]

/-- Two currents which agree on the bonds of `Z`. -/
def AgreeOnBonds (Z : Set Torus) (J J' : Forms) : Prop :=
  ∀ μ x, x ∈ bondsOf (S.ef ⁻¹' Z) μ → J' μ x = J μ x

/-- **An element of the fine space of `Z` vanishes off the bonds of `Z`.** -/
theorem space_val_eq_zero (hG : G.LieInput) {Z : Set Torus} (A : retainedTripleFineSpace hG Z) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∉ bondsOf (S.ef ⁻¹' Z) μ) : A.val μ x = 0 := by
  obtain ⟨y, hy⟩ := A.2
  rw [← hy]
  show (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun x => piProj hG (y μ x)) x = 0
  exact Set.indicator_of_notMem hx _

/-- **The pairing with a value of the fine space of `Z` reads the current on the bonds of `Z`.** -/
theorem space_pair_congr (hG : G.LieInput) {Z : Set Torus} (A : retainedTripleFineSpace hG Z) {J J' : Forms}
    (hJ : AgreeOnBonds Z J J') (a : ℂ) : pairForm1 a A.val J = pairForm1 a A.val J' :=
  pairForm1_congr_right a fun μ x hA => by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) μ
    · exact (hJ μ x hx).symm
    · exact absurd (space_val_eq_zero hG A hx) hA

/-- **The pairing `pair1` with a value of the fine space of `Z` reads the current on the bonds of `Z`.** -/
theorem space_pair1_congr (hG : G.LieInput) {Z : Set Torus} (A : retainedTripleFineSpace hG Z) {J J' : Forms}
    (hJ : AgreeOnBonds Z J J') (a : ℂ) : pair1 a A.val J = pair1 a A.val J' :=
  pair1_congr_right a fun μ x hA => by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) μ
    · exact (hJ μ x hx).symm
    · exact absurd (space_val_eq_zero hG A hx) hA

/-- **The compression reads the current on the bonds of `Z`.** -/
theorem compress_congr (hG : G.LieInput) {Z : Set Torus} {J J' : Forms} (hJ : AgreeOnBonds Z J J') :
    retainedTripleCompress hG Z J = retainedTripleCompress hG Z J' := by
  apply Subtype.ext
  funext μ x
  show (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun x => piProj hG (J μ x)) x =
    (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun x => piProj hG (J' μ x)) x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hJ μ x hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **The pairing of the lift with the current reads it on the bonds of `Z`.** -/
theorem lift_pair_congr (hG : G.LieInput) {Z : Set Torus} (op : RetainedTripleSetOperators hG Z) {J J' : Forms}
    (hJ : AgreeOnBonds Z J J') (ν : retainedTripleSetRows Z → Mat) :
    pairForm1 (aC S) (retainedTripleSetLift hG Z op ν) J = pairForm1 (aC S) (retainedTripleSetLift hG Z op ν) J' :=
  space_pair_congr hG (op.H (piFun hG (retainedTripleSetRows Z) ν)) hJ (aC S)

/-- **The pairing `pair1` of the lift with the current reads it on the bonds of `Z`.** -/
theorem lift_pair1_congr (hG : G.LieInput) {Z : Set Torus} (op : RetainedTripleSetOperators hG Z) {J J' : Forms}
    (hJ : AgreeOnBonds Z J J') (ν : retainedTripleSetRows Z → Mat) :
    pair1 (aC S) (retainedTripleSetLift hG Z op ν) J = pair1 (aC S) (retainedTripleSetLift hG Z op ν) J' :=
  space_pair1_congr hG (op.H (piFun hG (retainedTripleSetRows Z) ν)) hJ (aC S)

/-- **The quadratic operator reads the current on the bonds of `Z`.** -/
theorem quadOp_congr (hG : G.LieInput) {Z : Set Torus} (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {J J' : Forms} (hJ : AgreeOnBonds Z J J') :
    retainedTripleSetQuadraticOperator hG Z V J op = retainedTripleSetQuadraticOperator hG Z V J' op := by
  unfold retainedTripleSetQuadraticOperator
  have e : ((pairForm1 (aC S)).flip J ∘ₗ retainedTripleSetLift hG Z op ∘ₗ
      (LinearMap.pi fun c : retainedTripleSetRows Z => LinearMap.proj c.val :
        (LBond S → Mat) →ₗ[ℂ] (retainedTripleSetRows Z → Mat))) =
      (pairForm1 (aC S)).flip J' ∘ₗ retainedTripleSetLift hG Z op ∘ₗ
      (LinearMap.pi fun c : retainedTripleSetRows Z => LinearMap.proj c.val :
        (LBond S → Mat) →ₗ[ℂ] (retainedTripleSetRows Z → Mat)) := by
    exact LinearMap.ext fun r => lift_pair_congr hG op hJ _
  dsimp only
  rw [e]

/-- **The potential reads the current on the bonds of `Z`.** -/
theorem potential_congr (hG : G.LieInput) {Z : Set Torus} (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → retainedTripleSetRows Z → Mat) {J J' : Forms} (hJ : AgreeOnBonds Z J J') :
    retainedTripleSetPotential hG Z V J op D = retainedTripleSetPotential hG Z V J' op D := by
  funext A
  unfold retainedTripleSetPotential Vpot
  rw [lift_pair1_congr hG op hJ]

/-- **The solution at one point reads the current on the bonds of `Z`.** -/
theorem tripleSolCan_congr_source_on (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    {s s' : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms}
    (hs : AgreeOnBonds Z (retainedTripleSource V s) (retainedTripleSource V s'))
    (op : RetainedTripleSetOperators hG Z) (a₃ a₅ : ℝ) (ν : retainedTripleSetRows Z → Mat)
    (f : retainedTripleFineSpace hG Z) :
    tripleSolCan hG Z V s' op a₃ a₅ ν f = tripleSolCan hG Z V s op a₃ a₅ ν f := by
  have hq := quadOp_congr hG V op hs
  have hp := fun D => potential_congr hG V op D hs
  have hF : ∀ Abar f' A, tripleFixedMapCan hG Z V s' op a₃ Abar f' A =
      tripleFixedMapCan hG Z V s op a₃ Abar f' A := fun Abar f' A => by
    unfold tripleFixedMapCan retainedTripleSetGradient
    rw [← hq, ← hp]
  unfold tripleSolCan tripleFcan
  simp only [hF]

/-- **The field with parameters reads the current of the quadruple on the bonds of `Z(σ)` only**: at two quadruples
with the same configuration, currents which agree on the bonds of `Z(σ)`, and the same operators with parameters. -/
theorem paramField_congr_on {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set Torus}
    {hD : WalkBridge.GridDirichlet S hM hR ΩD} {RW : ℕ} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    {IH I0 IT : Type} (ωH : IH → WalkFamilies.RWalk hD RW)
    (KH : IH → WalkFamilies.Quad S N → (LBond S → Mat) →L[ℂ] Forms)
    (ω0 : I0 → WalkFamilies.RWalk hD RW) (K0 : I0 → WalkFamilies.Quad S N → (LBond S → Mat) →L[ℂ] Forms)
    (ωT : IT → WalkFamilies.RWalk hD RW)
    (KT : IT → WalkFamilies.Quad S N →
      (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms) →L[ℂ] Forms)
    (a₃ a₅ : ℝ) (s : Torus → ℂ) {Φ Φ' : WalkFamilies.Quad S N} (hU : Φ'.U = Φ.U)
    (hJ : AgreeOnBonds (WalkFamilies.ZSigma hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))
      (retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p)))
    (hH : WalkFamilies.opParam m n Yc ωH KH s Φ' = WalkFamilies.opParam m n Yc ωH KH s Φ)
    (h0 : WalkFamilies.opParam m n Yc ω0 K0 s Φ' = WalkFamilies.opParam m n Yc ω0 K0 s Φ)
    (hT : WalkFamilies.opParam m n Yc ωT KT s Φ' = WalkFamilies.opParam m n Yc ωT KT s Φ)
    (𝔟 : retainedTripleSetRows (WalkFamilies.ZSigma hD m n Yc σ) → Mat) :
    WalkFamilies.paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ' 𝔟 =
      WalkFamilies.paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟 := by
  unfold WalkFamilies.paramField
  have hops : WalkFamilies.paramTripleOps hG (WalkFamilies.ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ' =
      WalkFamilies.paramTripleOps hG (WalkFamilies.ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ := by
    unfold WalkFamilies.paramTripleOps
    rw [hH, h0, hT]
  rw [hops, compress_congr hG (Z := WalkFamilies.ZSigma hD m n Yc σ) (J := retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))
    (J' := retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p)) hJ |>.symm]
  rw [hU] at hJ ⊢
  exact tripleSolCan_congr_source_on hG _ Φ.U hJ _ a₃ a₅ 𝔟 _

end WalkLocal
end CoreLean
