module

public import CoreLean.MW4c1d

@[expose] public section

/-! # The assembly of `lem:minimiser-walks`: walks with a bound on the radii, and the local domains

The family of `G` of `thm:walk-structure` is taken with walks of the radii at most `2` (FINDINGS, 9 Dec 2026: the walks
of `Y = QGQ^*` have the radii `0` and `2`), by taking that theorem with `R_W = 2` and reading its walks as walks with
radii at most `R_W` (`RWalk.lift`, `IsWalkFamily.lift`: the conditions (W1)–(W3) see the walks through their cubes, and
a quadruple admissible for the radii up to `R_W` is admissible for the radii up to `2`). The inclusions of the local
domains `𝔔_Y ⊆ 𝔔_u ⊆ 𝔔_w` for smaller constants, the closure of `𝔔_u`, `𝔔_w`, `𝔔_Y` under the reset `(𝐔, 0, 0, 0)`, and
the restriction of data to `Ω_D = 𝕋`.
* `RWalk.lift`, `Admissible.down`, `IsWalkFamily.lift`, `lift_radius`, `reset_U`, `QY_mono_cE`, `QY_sub_Qu`,
  `Qu_mono'`, `Qu_sub_Qw`, `Qu_reset`, `Qw_reset`, `QY_reset`, `data_rest_univ`, `frameD_of_vw`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}

/-- **A walk with the radii at most `R` as a walk with the radii at most `R' ≥ R`**: the same cubes. -/
def RWalk.lift {R R' : ℕ} (h : R ≤ R') (ω : RWalk hD R) : RWalk hD R' :=
  ⟨ω.cubes, ω.ne, fun c hc => ⟨(ω.mem c hc).1, (ω.mem c hc).2.trans h⟩, ω.chain⟩

lemma RWalk.lift_cubes {R R' : ℕ} (h : R ≤ R') (ω : RWalk hD R) : (ω.lift h).cubes = ω.cubes := rfl

/-- **Admissibility for the radii up to `R'` gives admissibility for the radii up to `R ≤ R'`.** -/
lemma Admissible.down {R R' : ℕ} (hRR : R ≤ R') {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} (h : Admissible hD R' 𝔔 X Φ) : Admissible hD R 𝔔 X Φ :=
  fun q r hq hr hX => h q r hq (hr.trans hRR) hX

/-- **A family with walks of the radii at most `R` is a family with the lifted walks** (same numbers, terms,
constants). -/
theorem IsWalkFamily.lift {R R' : ℕ} (hRR : R ≤ R') {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁}
    {κ₂ : ObjKind (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
    {I : Type*} {ω : I → RWalk hD R} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ (fun ι => (ω ι).lift hRR) b K where
  b_nonneg := h.b_nonneg
  reads_last := fun ι Φ hΦ f => h.reads_last ι Φ (hΦ.down hRR) f
  vanishes_first := fun ι Φ hΦ f y hy => h.vanishes_first ι Φ (hΦ.down hRR) f y hy
  bound := fun ι Φ hΦ f y hy => h.bound ι Φ (hΦ.down hRR) f y hy
  local_quad := h.local_quad
  holo := fun ι U v _ _ _ φ hLie hΦ => h.holo ι U v φ hLie (hΦ.down hRR)
  covariant := fun ι Φ u hu hΦ hΦ' f => h.covariant ι Φ u hu (hΦ.down hRR) (hΦ'.down hRR) f
  majorant := h.majorant

/-- The lifted walks have the radii at most `R`. -/
lemma lift_radius {R R' : ℕ} (hRR : R ≤ R') {I : Type*} (ω : I → RWalk hD R) :
    ∀ ι, ∀ c ∈ ((ω ι).lift hRR).cubes, c.2 ≤ R := fun ι c hc => ((ω ι).mem c hc).2

/-- **The terms at the reset quadruple depend on the gauge field only.** -/
lemma reset_U {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} (K : I → Quad S N → E₁ →L[ℂ] E₂) :
    ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ.reset = K ι Φ'.reset := by
  intro ι Φ Φ' h
  unfold Quad.reset
  rw [h]

lemma QY_mono_cE (G : GaugeGroup N) {ccube cE cE' : ℝ} (h : cE ≤ cE') (RX : ℕ) (q : Cube S hM hR) (r : ℕ) :
    QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r ⊆ QY (hM := hM) (hR := hR) (N := N) G ccube cE' RX q r := by
  intro Φ hΦ
  unfold QY at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨hΦ.1, qSmall_mono_c h hΦ.2⟩
  · exact qSmall_mono_c h hΦ
  · exact hΦ

lemma Qu_mono' (G : GaugeGroup N) {c c' : ℝ} (h : c ≤ c') (q : Cube S hM hR) (r : ℕ) :
    Qu (hM := hM) (hR := hR) (N := N) G c q r ⊆ Qu (hM := hM) (hR := hR) (N := N) G c' q r := by
  intro Φ hΦ
  unfold Qu at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact qSmall_mono_c h hΦ
  · exact hΦ

lemma Qu_sub_Qw (G : GaugeGroup N) {c c' : ℝ} (h : c ≤ c') (q : Cube S hM hR) (r : ℕ) :
    Qu (hM := hM) (hR := hR) (N := N) G c q r ⊆ Qw (hM := hM) (hR := hR) (N := N) G c' q r := by
  intro Φ hΦ
  unfold Qu at hΦ
  unfold Qw
  split_ifs at hΦ ⊢
  · exact qSmall_mono_c h hΦ
  · exact hΦ

lemma QSmall_reset (G : GaugeGroup N) {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ : Quad S N}
    (h : Φ ∈ QSmall G c m q) : Φ.reset ∈ QSmall G c m q := h

lemma Qu_reset (G : GaugeGroup N) (c : ℝ) (q : Cube S hM hR) (r : ℕ) (Φ : Quad S N)
    (h : Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G c q r) : Φ.reset ∈ Qu (hM := hM) (hR := hR) (N := N) G c q r := by
  unfold Qu at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact Set.mem_univ _

lemma Qw_reset (G : GaugeGroup N) (c : ℝ) (q : Cube S hM hR) (r : ℕ) (Φ : Quad S N)
    (h : Φ ∈ Qw (hM := hM) (hR := hR) (N := N) G c q r) : Φ.reset ∈ Qw (hM := hM) (hR := hR) (N := N) G c q r := by
  unfold Qw at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact Set.mem_univ _

/-- **The data restricted to `Ω_D = 𝕋`** are the data. -/
lemma data_rest_univ (ν : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) :
    (dataKind (N := N) S).rest (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) ν = ν := by
  funext c
  simp [dataKind]

/-- **`vwFrameHyp` is `FrameProviderD`** (the same frames at the cubes of `𝒟`). -/
lemma frameD_of_vw {G : GaugeGroup N} {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {c : ℝ}
    (h : vwFrameHyp hD G c) : FrameProviderD G hD c := fun q Φ hq hΦ => h q Φ hq hΦ

end WalkFamilies
end CoreLean

end
