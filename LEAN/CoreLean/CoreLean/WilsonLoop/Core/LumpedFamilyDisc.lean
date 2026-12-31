module

public import CoreLean.WilsonLoop.Core.LumpedOscillationDisc
public import CoreLean.WilsonLoop.Core.OldTermBound
public import CoreLean.WilsonLoop.Core.StrictRoot
public import CoreLean.WilsonLoop.Core.DensityDefinedStep

/-!
# The family class of a transported reading

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`(5),
`prop:chain-membership`(iii). The moved second entry is the current
including its remainder. The member at zero supplies the real point
with the same base gauge field for every parameter.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  RelativeAverage RegularAverages AxialStraightLattice RetainedGauge RetainedUnit AverageHolo
  PairConcrete RetainedAdmissiblePair WalkLocal RetainedSmallField

namespace LumpedOscillation

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {Y : Finset (Site (SequenceAverages.N0 S))}
  {H : Form1 N (SequenceAverages.N0 S)} {W : Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {h : Fin j → Form1 N (SequenceAverages.N0 S)} {Z : ℝ}

/-- The first entry of the triple at each parameter, with the current
given by the formula for the second entry of the move. -/
theorem transportedDisc_pair (hJ : P.J = current (aC S) hG P.Ub) (z : ℂ) :
    let P' := P.move hG j Ω X (moveForm hG S W (z • H)) 0
    (transportedDisc S Y hG P.Ub H W Sb r B h z).1 = pairRestrict Y (P'.Ub,P'.J) := by
  intro P'
  let A := moveForm hG S W (z • H)
  have hu : P'.Ub = expMul (aC S) A P.Ub := by
    funext μ x
    change MovedPlaquette.move P.Ub A (a0 S) μ x = _
    simp only [MovedPlaquette.move,expMul,mul_smul,aC]
  have hj : P'.J = current (aC S) hG (expMul (aC S) A P.Ub) := by
    rw [← add_zero (current _ _ _)]
    exact P.move_J_eq (by rw [hJ,add_zero]) A
  rw [hu,hj]
  rfl

/-- Membership in the class used by the old terms. Only joined
membership of the moved pairs is needed, including at zero. -/
theorem evalFamilyIn_transportedDisc (hJ : P.J = current (aC S) hG P.Ub)
    (hU : ∀ μ x, P.Ub μ x ∈ G.carrier) (hZ : 0 < Z)
    (hj : ∀ z ∈ ball (0 : ℂ) Z, PairData.IsJoined Q ρ 𝓡 .strict
      (P.move hG j Ω X (moveForm hG S W (z • H)) 0))
    {Dom : Set (BdArgs N (SequenceAverages.N0 S) j Y)}
    (h0 : transportedDisc S Y hG P.Ub H W Sb r B h 0 ∈ Dom) :
    EvalFamilyIn Q ρ 𝓡 j Ω X Y Dom
      (linePolydisc (transportedDisc S Y hG P.Ub H W Sb r B h) Z) := by
  refine ⟨1,P.U,fun _ ↦ G.carrier.one_mem,?_,?_⟩
  · intro u hu
    have hz := mem_polydisc.1 hu (0 : Fin 1)
    refine ⟨_,hj (u (0 : Fin 1)) hz,rfl,rfl,rfl,rfl,?_⟩
    rw [PairOn.gauge_one,← transportedDisc_pair (Sb := Sb) (r := r) (B := B) (h := h) hJ]
    exact ⟨rfl,fun _ _ ↦ rfl⟩
  · have hreal := hj 0 (mem_ball_self hZ)
    rw [zero_smul,map_zero,PairData.move_zero] at hreal
    refine ⟨_,hreal,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · intro μ x
      exact ⟨hU μ x, hJ.symm ▸ current_mem_lie_of_isGField hG (a := aC S) rfl hU μ x⟩
    · exact (transportedDisc S Y hG P.Ub H W Sb r B h 0).2.1
    · exact (transportedDisc S Y hG P.Ub H W Sb r B h 0).2.2
    · have he := transportedDisc_pair (Ω := Ω) (X := X) (W := W) (H := H)
        (Y := Y) (Sb := Sb) (r := r) (B := B) (h := h) hJ 0
      dsimp only at he
      rw [zero_smul,map_zero,PairData.move_zero] at he
      rw [← he]
      exact h0

variable {π : CubeGrid (SequenceAverages.N0 S)} {Par : Type*} {T : BoundaryFamily N π j Par}
  {Y₀ : Finset π.Idx} {𝒟 : Set (Finset π.Idx)}
  {𝔘 : (Y : Finset π.Idx) → Set (PairOn N (T.support Y))}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {rb : BoundaryRadii}
  {geo : BoundaryGeometry π} {Sg : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : Par}

/-- The relic estimate on the actual transported triple. The inclusion
of `EvalFamilyIn` is the class condition of `OldTerm.isLe_of_joined`.
The disc needs no separate assumption about its holomorphy, its gauge
field or its real point. -/
theorem norm_relic_transportedDisc {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C)
    (hS : MoveSeq h₀ S) {𝔅 : Set (BPt S)}
    (hJ : P.J = current (aC S) hG P.Ub) (hU : ∀ μ x, P.Ub μ x ∈ G.carrier)
    (hle : G.carrier ≤ G.complexified) (hr : ∀ x, r x ∈ G.complexified)
    (hB : ∀ x, B x ∈ G.lieC)
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S P.Ub α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    (hZ : 1 < Z)
    (hsmall : ∀ z ∈ ball (0 : ℂ) Z, SmallMove G S c P.Ub 0 (moveForm hG S W (z • H)) α 𝔅)
    (hj : ∀ z ∈ ball (0 : ℂ) Z, PairData.IsJoined Q ρ 𝓡 .strict
      (P.move hG j Ω X (moveForm hG S W (z • H)) 0))
    {𝒜 : Set (PolydiscFamily (BdArgs N (SequenceAverages.N0 S) j (T.support Y₀)))} {b : ℝ}
    (ht : T.IsBoundaryShape G 𝒟 𝔘 Ωb rb geo Sg adm) (hY : Y₀ ∈ 𝒟)
    (hv : T.VariesBy Y₀ 𝒜 b)
    (heval : ∀ φ, EvalFamilyIn Q ρ 𝓡 j Ω X (T.support Y₀) (T.domain Y₀ F p) φ → φ ∈ 𝒜) :
    let q := transportedDisc S (T.support Y₀) hG P.Ub H W Sb r B h
    Set.MapsTo q (ball 0 Z) (T.domain Y₀ F p) →
    ‖discValue T Y₀ F p q 1 - discValue T Y₀ F p q 0‖ ≤ b / Z := by
  intro q hm
  have hz := one_pos.trans hZ
  exact norm_relic_disc ht hY hv hZ
    (heval _ (evalFamilyIn_transportedDisc hJ hU hz hj (hm (mem_ball_self hz))))
    (fun z hz ↦ analyticAt_transportedDisc K hS hb (hsmall z hz)) hm
    (fun z _ ↦ transportedDisc_complexified (fun μ x ↦ hle (hU μ x)) hr hB z)

omit [NeZero N] in
/-- A boundary reading on the transported disc. Its class bound keeps
the exponential of the linear size, as required for the count. -/
theorem norm_boundary_transportedDisc {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C)
    (hS : MoveSeq h₀ S) {𝔅 : Set (BPt S)}
    (hU : ∀ μ x, P.Ub μ x ∈ G.complexified) (hr : ∀ x, r x ∈ G.complexified)
    (hB : ∀ x, B x ∈ G.lieC)
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S P.Ub α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    (hZ : 1 < Z)
    (hsmall : ∀ z ∈ ball (0 : ℂ) Z, SmallMove G S c P.Ub 0 (moveForm hG S W (z • H)) α 𝔅)
    {B₀ κ : ℝ} (ht : T.IsBounded G 𝒟 𝔘 Ωb rb geo Sg adm B₀ κ) (hY : Y₀ ∈ 𝒟) :
    let q := transportedDisc S (T.support Y₀) hG P.Ub H W Sb r B h
    Set.MapsTo q (ball 0 Z) (T.domain Y₀ F p) →
    ‖discValue T Y₀ F p q 1 - discValue T Y₀ F p q 0‖ ≤
      2 * (B₀ * Real.exp (-κ * π.linSize Y₀)) / Z := by
  intro q hm
  exact norm_boundary_disc ht hY hZ
    (fun z hz ↦ analyticAt_transportedDisc K hS hb (hsmall z hz)) hm
    (fun z _ ↦ transportedDisc_complexified hU hr hB z)

open WalkFamilies

/-- The domain condition for either reading. The moved pairs use the
strict joined class of `prop:chain-membership`(iii). The remaining
conditions are the room, anchor, rotation and boundary field conditions
of the old term (`def:other-terms`). -/
theorem mapsTo_transportedDisc [CompactSpace G.carrier]
    {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀}
    {c : DensityConstants C G} {d : FamilyData N C Par} {Da n : ℕ} {lam : ℝ}
    {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D.toSeqDom))}
    {Q : PairSetting hG D.toSeqDom} {𝓡 : Set (Root D.toSeqDom N)}
    {dom : ℕ → Finset (Site C.size)}
    (hd : d.IsDefined D c Q ρ 𝓡 Da θmv τ 𝔉 dom n lam)
    {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} (hfl : fl ∈ 𝔉)
    (hreal : ∀ l μ x, fl l μ x ∈ G.lie) (p : Par)
    {P : PairData D.toSeqDom N} (hJ : P.J = current (aC D.toSeqDom) hG P.Ub)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hΩ : ∀ l ≤ d.j, Ω l = C.toScales.toTorus (dom l))
    (hreg : IsRegularIn hG D.toSeqDom τ d.j Ω (d.margin D) P.U)
    {H : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {W : Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))}
    {r : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {B : Site (SequenceAverages.N0 D.toSeqDom) → Matrix (Fin N) (Fin N) ℂ}
    {h : Fin d.j → Form1 N (SequenceAverages.N0 D.toSeqDom)} :
    let Y := (d.fam D c lam).support d.X
    let Sb := (d.geom D).boundaryBondsIn (d.bds D) Y
    let q := transportedDisc D.toSeqDom Y hG P.Ub H W Sb r B h
    let A := fun z : ℂ ↦ moveForm hG D.toSeqDom W (z • H)
    let M := fun z ↦ P.move hG d.j Ω (d.supp D) (A z) 0
    (∀ z ∈ ball (0 : ℂ) Z, PairData.IsJoined Q ρ 𝓡 .strict (M z)) →
    (∀ z ∈ ball (0 : ℂ) Z, (M z).HasRoom Q ρ n (ρ.θ * ρ.β / 8)
      {y | ∃ r ∈ d.regions, y ∈ CoreTerm.anchorSites D Da r}) →
    (∀ z ∈ ball (0 : ℂ) Z, ∀ r ∈ d.regions,
      AnchorMove D.toSeqDom r.1 (d.supp D) (CoreTerm.anchorSites D Da r) P.U (A z)
        (θmv r.1 * 4⁻¹ ^ (n - r.1))) →
    (∀ z ∈ ball (0 : ℂ) Z, let rad : BoundaryRadii := ⟨c.rotationRadius,lam,c.boundaryFieldRadius⟩
      IsRotation G (d.lay D) rad d.j Y (q z).2.1 ∧ (q z).2.1 ∈ d.rot D c lam ∧
        IsBoundaryField G rad d.j Sb (q z).2.2) →
    Set.MapsTo q (ball 0 Z) ((d.fam D c lam).domain d.X fl p) := by
  intro Y Sb q A M hj hroom hmv ha z hz
  obtain ⟨hr,hrad,hb⟩ := ha z hz
  have ht := hd.2 fl hfl hreal p n le_rfl P Ω hΩ (A z) (hj z hz) (hroom z hz)
    (hmv z hz) hreg _ _ hr hrad hb
  have he : (q z).1 = pairRestrict Y ((M z).Ub,(M z).J) :=
    transportedDisc_pair (Ω := Ω) (X := d.supp D) hJ z
  change (pairRestrict Y ((M z).Ub,(M z).J),(q z).2) ∈ _ at ht
  rw [← he] at ht
  exact ht

end LumpedOscillation

end CoreLean.WilsonLoop

end
