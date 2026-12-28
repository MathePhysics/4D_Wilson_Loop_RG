module

public import CoreLean.WilsonLoop.Core.BoundaryTransportLie
public import CoreLean.WilsonLoop.Core.EffectiveTerms

/-!
# The rotation and the boundary field of a move

`prop:boundary-potentials`(i) (Core, `BALABAN_CORE.tex`): for a small form `𝐇` the transformation `u_𝐇⁻¹`, also composed with a
rotation for a term at scale `n + 1`, is a rotation for a term at scale `j ≤ n`, and `𝒯_𝐇h` is a boundary field for it if `h` is
one for a term at scale `n + 1`.

* `SmallMove`: the conditions on the blocks of a set; `SmallMove.global`: the cut data satisfy the global conditions.
* `MoveConst`: the numbers `c` and `C` of the transformation `u_𝐇` and of the transport, with their properties;
  `exists_moveConst`.
* `moveGauge`, `moveRotation`, `moveField`: the transformation on the support, the rotation `u_𝐇⁻¹r`, and the boundary field `𝒯_𝐇h`.
* `isRotation_moveRotation`, `anchorBound_moveRotation`, `isBoundaryField_moveField`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The conditions on a sequence: the side `L = 2h + 1 ≥ 11`, `m_𝕋 ≥ 2`, and `2L ≤ RM`. -/
structure MoveSeq (h : ℕ) (S : SeqDom) : Prop where
  half : hS S = h
  L_le : 11 ≤ S.L
  mT_le : 2 ≤ S.mT
  RM_le : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The numbers of a move under the global conditions: for the forms with sizes at most `c` the transformation `u_𝐇` is holomorphic, has its values in
`Gᶜ`, and is within `Ct` of the identity on a block on which the form has the size `t`; and the boundary field `𝒯_𝐇(b)` is within
`Ct` of `b`, holomorphic, and in `𝔤ᶜ` (`lem:admissible-pair`, `lem:boundary-transport`). -/
structure GlobalMoveConst (G : GaugeGroup N) (h : ℕ) (c C : ℝ) : Prop where
  c_pos : 0 < c
  C_pos : 0 < C
  holo : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α → ∀ x : Fine[S],
    AnalyticAt ℂ (fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat)) (A, H) ∧
      pairTransformation S U₀ A H x ∈ G.complexified
  real : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
    (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) → ∀ x : Fine[S], pairTransformation S U₀ A H x ∈ G.carrier
  principal : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α → ∀ x : Fine[S],
    principalAdmissibleTransformation S .mean (moveC U₀ (aC S • A)) (moveC (moveC U₀ (aC S • A)) (aC S • H)) x = pairTransformation S U₀ A H x
  size : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
    ∀ (p : BPt S), 1 ≤ p.val.1 → ∀ t : ℝ, 0 ≤ t → t ≤ c →
      (∀ ρ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ ρ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖H ρ x‖ ≤ t) →
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val → AnchorBound (pairTransformation S U₀ A H x) (C * t)
  field : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
    ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), MoveBlocks S U₀ α Set.univ n p₁ p₂ μ y → ∀ (t : ℝ), 0 ≤ t → t ≤ c →
      (∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → vectorBlockSpacing S x * ‖H ρ x‖ ≤ t) →
        ∀ b ∈ G.lieC, ‖b‖ ≤ 1 / 16 → ‖fieldTransport S U₀ A H n μ y b - b‖ ≤ C * t ∧
          fieldTransport S U₀ A H n μ y b ∈ G.lieC ∧
          AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat => fieldTransport S U₀ z.1 z.2.1 n μ y z.2.2) (A, H, b)
  gauge : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
    ∀ v : Fine[S] → GLN, (∀ x, v x ∈ G.carrier) →
      (∀ x : Fine[S], pairTransformation S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) x =
        v x * pairTransformation S U₀ A H x * (v x)⁻¹) ∧
      ∀ n ≤ S.k, ∀ (μ : Fin 4) (y : Level[S, n]) (b : Mat),
        fieldTransport S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) n μ y (Ad (v (SFCov.ups (hS S) S.mT S.k n y)) b) =
          Ad (v (SFCov.ups (hS S) S.mT S.k n y)) (fieldTransport S U₀ A H n μ y b)
  real_field : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
    (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) → ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]),
      MoveBlocks S U₀ α Set.univ n p₁ p₂ μ y → ∀ b ∈ G.lie, ‖b‖ ≤ 1 / 16 → fieldTransport S U₀ A H n μ y b ∈ G.lie

theorem exists_globalMoveConst [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, GlobalMoveConst G h c C := by
  obtain ⟨c₀, C, _, _, _, hc₀, hC, hT⟩ := exists_fieldTransport G hGc h hh
  obtain ⟨c₁, hc₁, hM⟩ := exists_fieldTransport_mem G hGc h hh
  obtain ⟨c₄, -, cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hPair⟩ := exists_admissiblePair_of_charts G hGc h hh
  set P := pairSizeConstant c₄ C₁ C₂ with hPdef
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity : 0 < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  set c := min (min c₀ c₁) (min (cSmall / 4) (1 / P)) with hc
  have k1 : c ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : c ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : c ≤ cSmall / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : c ≤ 1 / P := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := lt_min (lt_min hc₀ hc₁) (lt_min (by positivity) (by positivity))
  have hPc : ∀ s : ℝ, s ≤ c → P * s ≤ 1 := fun s hs => by
    have := (le_div_iff₀ hP0).1 (hs.trans k4); linarith only [this]
  have hpair := fun (S : SeqDom) (hS : MoveSeq h S) (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (hs : GlobalMove G S c U₀ A H α) =>
    hPair S hS.half U₀ A H α hs.nonneg (hs.le.trans (by linarith only [k3, hcS])) hs.gauge hs.chart hs.mem
      fun μ x => ⟨(hs.size μ x).1.trans k3, (hs.size μ x).2.trans k3⟩
  refine ⟨c, max C (12 * C₁), hc0, lt_max_of_lt_left hC, fun S hS U₀ A H α hs x => ⟨(hpair S hS U₀ A H α hs).1.holomorphic x,
    (hpair S hS U₀ A H α hs).2 x⟩, fun S hS U₀ A H α hs => (hpair S hS U₀ A H α hs).1.real, fun S hS U₀ A H α hs => (hpair S hS U₀ A H α hs).1.principal, ?_, ?_,
    fun S hS U₀ A H α hs v hv => ⟨((hpair S hS U₀ A H α hs).1.covariant v hv).2, fun n hn μ y b =>
      fieldTransport_gauge (hpair S hS U₀ A H α hs).1 hn μ y b v hv⟩,
    fun S hS U₀ A H α hs hA hH n p₁ p₂ μ y hB b hb hbn => (hM S hS.half hS.L_le hS.mT_le hS.RM_le U₀ A H α (hs.mono k2) n
      p₁ p₂ μ y hB b (GaugeGroup.lie_subset_lieC hb) hbn).2 hA hH hb⟩
  · intro S hS U₀ A H α hs p hp t ht htc hH x hx
    have s1 : admissibleBlockFieldSize S p H ≤ t := admissibleBlockFieldSize_le ht hH
    have s2 : admissibleBlockFieldSize S p A ≤ c := admissibleBlockFieldSize_le hc0.le fun ρ z h0 _ => by
      rw [← determiningBlock_local_spacing S p z h0]; exact (hs.size ρ z).1
    obtain ⟨h1, h2, -⟩ := (hpair S hS U₀ A H α hs).1.size p hp (hPc _ (s1.trans htc)) (hPc _ s2) x hx
    have h3 := (mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 12 * C₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C (12 * C₁)) ht)
    exact ⟨h1.trans h3, h2.trans h3⟩
  · intro S hS U₀ A H α hs n p₁ p₂ μ y hB t ht htc hH b hb hbn
    obtain ⟨-, h1⟩ := (hT S hS.half hS.L_le hS.RM_le U₀ A H α (hs.mono k1)).2 n p₁ p₂ μ y hB t ht (htc.trans k1) hH
    obtain ⟨-, h2, h3⟩ := h1 b hbn
    exact ⟨h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht),
      (hM S hS.half hS.L_le hS.mT_le hS.RM_le U₀ A H α (hs.mono k2) n p₁ p₂ μ y hB b hb hbn).1, h3⟩

/-! ### Moves which are small on some blocks -/

/-- The sites of the blocks of a set `𝔅` of determining blocks. -/
def blockSet (S : SeqDom) (𝔅 : Set (BPt S)) : Set Fine[S] := {x | determiningBlockOfFine S x ∈ 𝔅}

theorem mem_blockSet {S : SeqDom} {𝔅 : Set (BPt S)} {p : BPt S} (hp : p ∈ 𝔅) {x : Fine[S]} (hx : S.ef x ∈ S.Δy p.val) : x ∈ blockSet S 𝔅 := by
  show determiningBlockOfFine S x ∈ 𝔅
  rwa [determiningBlockOfFine_eq S x p hx]

theorem mem_of_mem_blockSet {S : SeqDom} {𝔅 : Set (BPt S)} {p : BPt S} {x : Fine[S]} (hx : x ∈ blockSet S 𝔅) (hp : S.ef x ∈ S.Δy p.val) : p ∈ 𝔅 := by
  rw [← determiningBlockOfFine_eq S x p hp]; exact hx

theorem MoveBlocks.subset {S : SeqDom} {U₀ : Cfg[S]} {α : ℝ} {𝔅 : Set (BPt S)} {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (h : MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y) : twoBlocks S p₁ p₂ ⊆ blockSet S 𝔅 := by
  rintro x (hx | hx)
  exacts [mem_blockSet h.mem₁ hx, mem_blockSet h.mem₂ hx]

/-- **A small move**, with conditions on the blocks of a set `𝔅` only: `U₀` is a gauge field with the plaquette charts of these blocks, and the forms `A` and `𝐇`,
with values in `𝔤ᶜ`, have small numbers there, in the units of the layers. A step of the renormalisation gives these conditions near the domain of a term, not
on the whole lattice. -/
structure SmallMove (G : GaugeGroup N) (S : SeqDom) (c : ℝ) (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)) : Prop where
  nonneg : 0 ≤ α
  le : (S.L : ℝ) ^ 2 * α ≤ c
  gauge : LatticeKappa.IsGField G U₀
  chart : ∀ p ∈ 𝔅, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U₀ α
  mem : ∀ μ x, A μ x ∈ G.lieC ∧ H μ x ∈ G.lieC
  size : ∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → vectorBlockSpacing S x * ‖A μ x‖ ≤ c ∧ vectorBlockSpacing S x * ‖H μ x‖ ≤ c

open Classical in
/-- The gauge field which is `U₀` on the bonds of the blocks of `𝔅` and `1` elsewhere. -/
def cutConfigOn (S : SeqDom) (𝔅 : Set (BPt S)) (U₀ : Cfg[S]) : Cfg[S] :=
  fun μ x => if x ∈ blockSet S 𝔅 ∧ x + unit _ μ ∈ blockSet S 𝔅 then U₀ μ x else 1

open Classical in
/-- The form which is `A` on the bonds of the blocks of `𝔅` and `0` elsewhere. -/
def cutFormOn (S : SeqDom) (𝔅 : Set (BPt S)) : Forms[S] →L[ℂ] Forms[S] :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x =>
    if x ∈ blockSet S 𝔅 ∧ x + unit _ μ ∈ blockSet S 𝔅 then
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) μ)
    else 0

theorem cutConfigOn_apply {S : SeqDom} {𝔅 : Set (BPt S)} (U₀ : Cfg[S]) {μ : Fin 4} {x : Fine[S]} (h0 : x ∈ blockSet S 𝔅)
    (h1 : x + unit _ μ ∈ blockSet S 𝔅) : cutConfigOn S 𝔅 U₀ μ x = U₀ μ x := ite_eq_left ⟨h0, h1⟩

theorem cutFormOn_apply {S : SeqDom} {𝔅 : Set (BPt S)} (A : Forms[S]) {μ : Fin 4} {x : Fine[S]} (h0 : x ∈ blockSet S 𝔅)
    (h1 : x + unit _ μ ∈ blockSet S 𝔅) : cutFormOn S 𝔅 A μ x = A μ x := by
  simp only [cutFormOn, ContinuousLinearMap.pi_apply]
  rw [ite_eq_left ⟨h0, h1⟩]; rfl

/-- A value of the cut form is a value of the form at a bond of the blocks, or `0`. -/
theorem cutFormOn_cases {S : SeqDom} {𝔅 : Set (BPt S)} (A : Forms[S]) (μ : Fin 4) (x : Fine[S]) :
    ((x ∈ blockSet S 𝔅 ∧ x + unit _ μ ∈ blockSet S 𝔅) ∧ cutFormOn S 𝔅 A μ x = A μ x) ∨ cutFormOn S 𝔅 A μ x = 0 := by
  by_cases h : x ∈ blockSet S 𝔅 ∧ x + unit _ μ ∈ blockSet S 𝔅
  · exact Or.inl ⟨h, cutFormOn_apply A h.1 h.2⟩
  · refine Or.inr ?_
    simp only [cutFormOn, ContinuousLinearMap.pi_apply]
    rw [ite_eq_right h]; rfl

/-- **The cut data of a small move satisfy the global conditions.** -/
theorem SmallMove.global [NeZero N] {G : GaugeGroup N} {h : ℕ} {S : SeqDom} (hS : MoveSeq h S) {c : ℝ} {U₀ : Cfg[S]} {A H : Forms[S]} {α : ℝ} {𝔅 : Set (BPt S)}
    (hc : 0 ≤ c) (hs : SmallMove G S c U₀ A H α 𝔅) : GlobalMove G S c (cutConfigOn S 𝔅 U₀) (cutFormOn S 𝔅 A) (cutFormOn S 𝔅 H) α := by
  have h0 : (0 : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  refine ⟨hs.nonneg, hs.le, fun μ x => ?_, fun p hp => ?_, fun μ x => ⟨?_, ?_⟩, fun μ x => ⟨?_, ?_⟩⟩
  · unfold cutConfigOn
    split_ifs
    exacts [hs.gauge μ x, G.carrier.one_mem]
  · by_cases hpB : p ∈ 𝔅
    · exact ⟨U₀, hs.gauge, fun μ x h1 h2 => (cutConfigOn_apply U₀ (mem_blockSet hpB h1) (mem_blockSet hpB h2)).symm, hs.chart p hpB hp⟩
    · refine ⟨fun _ _ => 1, fun _ _ => G.carrier.one_mem, fun μ x h1 h2 => (ite_eq_right fun h3 => hpB (mem_of_mem_blockSet h3.1 h1)).symm, ?_⟩
      refine determiningBlock_chart_plaquettes S p hp hS.RM_le _ hs.nonneg fun i _ μ ν x _ _ => ?_
      have e : (CoreLean.plaq (fun _ _ => (1 : GLN)) μ ν x : GLN) = 1 := by rw [plaq_eq]; simp only [mul_one, _root_.inv_one]
      rw [e, Units.val_one, sub_self, show CoreLean.hs (0 : Mat) = 0 from SupportCont.hs_zero]
      exact mul_nonneg hs.nonneg (sq_nonneg _)
  · rcases cutFormOn_cases (𝔅 := 𝔅) A μ x with ⟨-, e⟩ | e <;> rw [e]
    exacts [(hs.mem μ x).1, h0]
  · rcases cutFormOn_cases (𝔅 := 𝔅) H μ x with ⟨-, e⟩ | e <;> rw [e]
    exacts [(hs.mem μ x).2, h0]
  · rcases cutFormOn_cases (𝔅 := 𝔅) A μ x with ⟨hx, e⟩ | e <;> rw [e]
    · exact (hs.size μ x hx.1 hx.2).1
    · rw [norm_zero, mul_zero]; exact hc
  · rcases cutFormOn_cases (𝔅 := 𝔅) H μ x with ⟨hx, e⟩ | e <;> rw [e]
    · exact (hs.size μ x hx.1 hx.2).2
    · rw [norm_zero, mul_zero]; exact hc

/-- The transformation at a site of the blocks reads the cut data. -/
theorem pairTransformation_cut {S : SeqDom} {𝔅 : Set (BPt S)} (U₀ : Cfg[S]) (A H : Forms[S]) {x : Fine[S]} (hx : x ∈ blockSet S 𝔅) :
    pairTransformation S U₀ A H x = pairTransformation S (cutConfigOn S 𝔅 U₀) (cutFormOn S 𝔅 A) (cutFormOn S 𝔅 H) x :=
  pairTransformation_local S _ _ A H _ _ (determiningBlockOfFine S x) (fun _ _ h1 h2 => (cutConfigOn_apply U₀ (mem_blockSet hx h1) (mem_blockSet hx h2)).symm)
    (fun _ _ h1 h2 => (cutFormOn_apply A (mem_blockSet hx h1) (mem_blockSet hx h2)).symm)
    (fun _ _ h1 h2 => (cutFormOn_apply H (mem_blockSet hx h1) (mem_blockSet hx h2)).symm) x (mem_determiningBlockOfFine S x)

/-- The transport of the boundary field at a bond of the blocks reads the cut data. -/
theorem fieldTransport_cut [NeZero N] {h : ℕ} {S : SeqDom} (hS : MoveSeq h S) {U₀ : Cfg[S]} {α : ℝ} {𝔅 : Set (BPt S)} {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (hB : MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y) (A H : Forms[S]) (b : Mat) :
    fieldTransport S U₀ A H n μ y b = fieldTransport S (cutConfigOn S 𝔅 U₀) (cutFormOn S 𝔅 A) (cutFormOn S 𝔅 H) n μ y b :=
  fieldTransport_congr hS.mT_le hB.toBondBlocks (fun _ _ h1 h2 => (cutConfigOn_apply U₀ (hB.subset h1) (hB.subset h2)).symm)
    (fun _ _ h1 h2 => (cutFormOn_apply A (hB.subset h1) (hB.subset h2)).symm) (fun _ _ h1 h2 => (cutFormOn_apply H (hB.subset h1) (hB.subset h2)).symm) b

/-- The two blocks of a bond for the cut gauge field. -/
theorem MoveBlocks.cut {S : SeqDom} {U₀ : Cfg[S]} {α : ℝ} {𝔅 : Set (BPt S)} {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (h : MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y) : MoveBlocks S (cutConfigOn S 𝔅 U₀) α Set.univ n p₁ p₂ μ y := by
  refine ⟨h.toBondBlocks, Set.mem_univ _, Set.mem_univ _, fun ρ ν x h0 h1 h2 h3 => ?_⟩
  have h3' : x + unit _ ν + unit _ ρ ∈ blockSet S 𝔅 := by rw [add_right_comm]; exact h.subset h3
  have e : CoreLean.plaq (cutConfigOn S 𝔅 U₀) ρ ν x = CoreLean.plaq U₀ ρ ν x := by
    simp only [plaq_eq, cutConfigOn_apply U₀ (h.subset h0) (h.subset h1), cutConfigOn_apply U₀ (h.subset h0) (h.subset h2),
      cutConfigOn_apply U₀ (h.subset h1) (h.subset h3), cutConfigOn_apply U₀ (h.subset h2) h3']
  rw [e]
  exact h.plaq ρ ν x h0 h1 h2 h3

/-- **The numbers of a move**: for the forms with sizes at most `c` on the blocks of `𝔅` the transformation `u_𝐇` is at the sites of these blocks holomorphic, has
its values in `Gᶜ`, and is within `Ct` of the identity on a block on which the form has the size `t`; and the boundary field `𝒯_𝐇(b)` at a bond with its two blocks in
`𝔅` is within `Ct` of `b`, holomorphic, and in `𝔤ᶜ` (`lem:admissible-pair`, `lem:boundary-transport`). -/
structure MoveConst (G : GaugeGroup N) (h : ℕ) (c C : ℝ) : Prop where
  c_pos : 0 < c
  C_pos : 0 < C
  holo : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 → ∀ x ∈ blockSet S 𝔅,
    AnalyticAt ℂ (fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat)) (A, H) ∧
      pairTransformation S U₀ A H x ∈ G.complexified
  real : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 →
    (∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → A μ x ∈ G.lie) → (∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → H μ x ∈ G.lie) → ∀ x ∈ blockSet S 𝔅, pairTransformation S U₀ A H x ∈ G.carrier
  principal : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 → ∀ x ∈ blockSet S 𝔅,
    principalAdmissibleTransformation S .mean (moveC U₀ (aC S • A)) (moveC (moveC U₀ (aC S • A)) (aC S • H)) x = pairTransformation S U₀ A H x
  size : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 →
    ∀ p ∈ 𝔅, 1 ≤ p.val.1 → ∀ t : ℝ, 0 ≤ t → t ≤ c →
      (∀ ρ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ ρ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖H ρ x‖ ≤ t) →
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val → AnchorBound (pairTransformation S U₀ A H x) (C * t)
  field : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 →
    ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y → ∀ (t : ℝ), 0 ≤ t → t ≤ c →
      (∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → vectorBlockSpacing S x * ‖H ρ x‖ ≤ t) →
        ∀ b ∈ G.lieC, ‖b‖ ≤ 1 / 16 → ‖fieldTransport S U₀ A H n μ y b - b‖ ≤ C * t ∧
          fieldTransport S U₀ A H n μ y b ∈ G.lieC ∧
          AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat => fieldTransport S U₀ z.1 z.2.1 n μ y z.2.2) (A, H, b)
  gauge : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 →
    ∀ v : Fine[S] → GLN, (∀ x, v x ∈ G.carrier) →
      (∀ x ∈ blockSet S 𝔅, pairTransformation S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) x =
        v x * pairTransformation S U₀ A H x * (v x)⁻¹) ∧
      ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y → ∀ b : Mat,
        fieldTransport S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) n μ y (Ad (v (SFCov.ups (hS S) S.mT S.k n y)) b) =
          Ad (v (SFCov.ups (hS S) S.mT S.k n y)) (fieldTransport S U₀ A H n μ y b)
  real_field : ∀ (S : SeqDom), MoveSeq h S → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) (𝔅 : Set (BPt S)), SmallMove G S c U₀ A H α 𝔅 →
    (∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → A μ x ∈ G.lie) → (∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → H μ x ∈ G.lie) → ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]),
      MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y → ∀ b ∈ G.lie, ‖b‖ ≤ 1 / 16 → fieldTransport S U₀ A H n μ y b ∈ G.lie

/-- **The numbers of a move exist** and depend on `L` and `G` only. -/
theorem exists_moveConst [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, MoveConst G h c C := by
  obtain ⟨c, C, K⟩ := exists_globalMoveConst G hGc h hh
  have key : ∀ (S : SeqDom) (𝔅 : Set (BPt S)) (E : Forms[S]), (∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → E μ x ∈ G.lie) → ∀ μ x, cutFormOn S 𝔅 E μ x ∈ G.lie := by
    intro S 𝔅 E hE μ x
    rcases cutFormOn_cases (𝔅 := 𝔅) E μ x with ⟨hx, e⟩ | e <;> rw [e]
    exacts [hE μ x hx.1 hx.2, G.zero_mem_lie]
  refine ⟨c, C, K.c_pos, K.C_pos, fun S hSq U₀ A H α 𝔅 hs x hx => ⟨?_, ?_⟩, fun S hSq U₀ A H α 𝔅 hs hA hH x hx => ?_, fun S hSq U₀ A H α 𝔅 hs x hx => ?_,
    fun S hSq U₀ A H α 𝔅 hs p hpB hp t ht htc hHt x hx => ?_, fun S hSq U₀ A H α 𝔅 hs n p₁ p₂ μ y hB t ht htc hHt b hb hbn => ⟨?_, ?_, ?_⟩,
    fun S hSq U₀ A H α 𝔅 hs v hv => ⟨fun x hx => ?_, fun n p₁ p₂ μ y hB b => ?_⟩, fun S hSq U₀ A H α 𝔅 hs hA hH n p₁ p₂ μ y hB b hb hbn => ?_⟩
  · have h1 := (K.holo S hSq _ _ _ α (hs.global hSq K.c_pos.le) x).1.comp_of_eq (g := fun z : Forms[S] × Forms[S] =>
      (pairTransformation S (cutConfigOn S 𝔅 U₀) z.1 z.2 x : Mat)) (f := fun z : Forms[S] × Forms[S] => (cutFormOn S 𝔅 z.1, cutFormOn S 𝔅 z.2)) (x := (A, H))
      ((((cutFormOn S 𝔅).analyticAt _).comp_of_eq analyticAt_fst rfl).prod (((cutFormOn S 𝔅).analyticAt _).comp_of_eq analyticAt_snd rfl)) rfl
    exact h1.congr (Filter.Eventually.of_forall fun z => congrArg Units.val (pairTransformation_cut U₀ z.1 z.2 hx).symm)
  · rw [pairTransformation_cut U₀ A H hx]
    exact (K.holo S hSq _ _ _ α (hs.global hSq K.c_pos.le) x).2
  · rw [pairTransformation_cut U₀ A H hx]
    exact K.real S hSq _ _ _ α (hs.global hSq K.c_pos.le) (key S 𝔅 A hA) (key S 𝔅 H hH) x
  · rw [pairTransformation_cut U₀ A H hx, ← K.principal S hSq _ _ _ α (hs.global hSq K.c_pos.le) x]
    refine principalAdmissibleTransformation_move_congr_on_determining_block S .mean (determiningBlockOfFine S x) (fun i hi => ?_) (fun μ z h1 h2 => ?_)
      (fun μ z h1 h2 => (cutFormOn_apply H (mem_blockSet hx h1) (mem_blockSet hx h2)).symm) x (mem_determiningBlockOfFine S x)
    · exact (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hi.trans_le (determiningBlockOfFine S x).property.1))
    · simp only [moveC, Pi.smul_apply, cutConfigOn_apply U₀ (mem_blockSet hx h1) (mem_blockSet hx h2), cutFormOn_apply A (mem_blockSet hx h1) (mem_blockSet hx h2)]
  · rw [pairTransformation_cut U₀ A H (mem_blockSet hpB hx)]
    refine K.size S hSq _ _ _ α (hs.global hSq K.c_pos.le) p hp t ht htc (fun ρ z h1 h2 => ?_) x hx
    rw [cutFormOn_apply H (mem_blockSet hpB h1) (mem_blockSet hpB h2)]; exact hHt ρ z h1 h2
  · rw [fieldTransport_cut hSq hB]
    refine (K.field S hSq _ _ _ α (hs.global hSq K.c_pos.le) n p₁ p₂ μ y hB.cut t ht htc (fun ρ z h1 h2 => ?_) b hb hbn).1
    rw [cutFormOn_apply H (hB.subset h1) (hB.subset h2)]; exact hHt ρ z h1 h2
  · rw [fieldTransport_cut hSq hB]
    refine (K.field S hSq _ _ _ α (hs.global hSq K.c_pos.le) n p₁ p₂ μ y hB.cut t ht htc (fun ρ z h1 h2 => ?_) b hb hbn).2.1
    rw [cutFormOn_apply H (hB.subset h1) (hB.subset h2)]; exact hHt ρ z h1 h2
  · have h1 := (K.field S hSq _ _ _ α (hs.global hSq K.c_pos.le) n p₁ p₂ μ y hB.cut t ht htc (fun ρ z h1 h2 => by
      rw [cutFormOn_apply H (hB.subset h1) (hB.subset h2)]; exact hHt ρ z h1 h2) b hb hbn).2.2.comp_of_eq
      (g := fun z : Forms[S] × Forms[S] × Mat => fieldTransport S (cutConfigOn S 𝔅 U₀) z.1 z.2.1 n μ y z.2.2)
      (f := fun z : Forms[S] × Forms[S] × Mat => (cutFormOn S 𝔅 z.1, cutFormOn S 𝔅 z.2.1, z.2.2)) (x := (A, H, b))
      ((((cutFormOn S 𝔅).analyticAt _).comp_of_eq analyticAt_fst rfl).prod
        ((((cutFormOn S 𝔅).analyticAt _).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl).prod (analyticAt_snd.comp analyticAt_snd))) rfl
    exact h1.congr (Filter.Eventually.of_forall fun z => (fieldTransport_cut hSq hB z.1 z.2.1 z.2.2).symm)
  · rw [pairTransformation_cut U₀ A H hx, ← (K.gauge S hSq _ _ _ α (hs.global hSq K.c_pos.le) v hv).1 x]
    refine pairTransformation_local S _ _ _ _ _ _ (determiningBlockOfFine S x) (fun μ z h1 h2 => ?_) (fun μ z h1 h2 => ?_) (fun μ z h1 h2 => ?_) x
      (mem_determiningBlockOfFine S x)
    · simp only [Config.gauge, cutConfigOn_apply U₀ (mem_blockSet hx h1) (mem_blockSet hx h2)]
    · simp only [gaugeForm, cutFormOn_apply A (mem_blockSet hx h1) (mem_blockSet hx h2)]
    · simp only [gaugeForm, cutFormOn_apply H (mem_blockSet hx h1) (mem_blockSet hx h2)]
  · rw [fieldTransport_cut hSq hB, ← (K.gauge S hSq _ _ _ α (hs.global hSq K.c_pos.le) v hv).2 n ((Nat.le_succ n).trans hB.le) μ y b]
    refine fieldTransport_congr hSq.mT_le hB.toBondBlocks (fun μ z h1 h2 => ?_) (fun μ z h1 h2 => ?_) (fun μ z h1 h2 => ?_) _
    · simp only [Config.gauge, cutConfigOn_apply U₀ (hB.subset h1) (hB.subset h2)]
    · simp only [gaugeForm, cutFormOn_apply A (hB.subset h1) (hB.subset h2)]
    · simp only [gaugeForm, cutFormOn_apply H (hB.subset h1) (hB.subset h2)]
  · rw [fieldTransport_cut hSq hB]
    exact K.real_field S hSq _ _ _ α (hs.global hSq K.c_pos.le) (key S 𝔅 A hA) (key S 𝔅 H hH) n p₁ p₂ μ y hB.cut b hb hbn

/-! ### The rotation -/

/-- The bound of `Ad` for a matrix near the identity. -/
theorem AnchorBound.adBound [NeZero N] {W : GLN} {a b : ℝ} (hW : AnchorBound W a) (h : 2 * a + a ^ 2 ≤ b) :
    AdBound W (1 + b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hW.1
  have hn : ∀ V : Mat, ‖V - 1‖ ≤ a → ‖V‖ ≤ 1 + a := fun V hV => by
    calc ‖V‖ = ‖(V - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 1 + a := by rw [norm_one]; linarith only [hV]
  have key : ∀ V : GLN, AnchorBound V a → ∀ Z : Mat, ‖Ad V Z‖ ≤ (1 + b) * ‖Z‖ := fun V hV Z => by
    have h1 : (1 + a) * ‖Z‖ * (1 + a) ≤ (1 + b) * ‖Z‖ := by
      have := mul_le_mul_of_nonneg_right h (norm_nonneg Z)
      linarith only [this]
    exact (GroupMean.norm_Ad_le V Z).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hn _ hV.1) (norm_nonneg _))
      (hn _ hV.2) (norm_nonneg _) (by positivity)).trans h1)
  exact fun Z => ⟨key W hW Z, key W⁻¹ ⟨hW.2, by rw [inv_inv]; exact hW.1⟩ Z⟩

theorem AnchorBound.mono {W : GLN} {a b : ℝ} (h : a ≤ b) (hW : AnchorBound W a) : AnchorBound W b := ⟨hW.1.trans h, hW.2.trans h⟩

theorem AnchorBound.inv {W : GLN} {a : ℝ} (hW : AnchorBound W a) : AnchorBound W⁻¹ a := ⟨hW.2, by rw [inv_inv]; exact hW.1⟩

/-- The bounds of `Ad` multiply. -/
theorem AdBound.mul {V W : GLN} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : AdBound V a) (hW : AdBound W b) :
    AdBound (V * W) (a * b) := fun Z => by
  constructor
  · rw [Ad_mul, mul_assoc]
    exact (hV _).1.trans (mul_le_mul_of_nonneg_left (hW Z).1 ha)
  · rw [mul_inv_rev, Ad_mul, mul_comm a b, mul_assoc]
    exact (hW _).2.trans (mul_le_mul_of_nonneg_left (hV Z).2 hb)

theorem adBound_one {c : ℝ} (hc : 1 ≤ c) : AdBound (1 : GLN) c := fun Z => by
  rw [_root_.inv_one, Ad_one]
  exact ⟨le_mul_of_one_le_left (norm_nonneg _) hc, le_mul_of_one_le_left (norm_nonneg _) hc⟩

theorem AdBound.mono {W : GLN} {a b : ℝ} (h : a ≤ b) (hW : AdBound W a) : AdBound W b := fun Z =>
  ⟨(hW Z).1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg Z)), (hW Z).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg Z))⟩

open Classical in
/-- The transformation `u_𝐇` at the sites of the support `Y` of a term, and `1` elsewhere: off the support the term does not read it, and there the gauge field need
not be regular. -/
def moveGauge (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S]) (Y : Finset Fine[S]) : Fine[S] → GLN :=
  fun x => if x ∈ Y then pairTransformation S U₀ A H x else 1

/-- **The rotation of a move**: `u_𝐇⁻¹r` at the sites of the support `Y`, and `r` elsewhere. -/
def moveRotation (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S]) (Y : Finset Fine[S]) (r : Fine[S] → GLN) : Fine[S] → GLN :=
  fun x => (moveGauge S U₀ A H Y x)⁻¹ * r x

theorem moveGauge_of_mem {S : SeqDom} (U₀ : Cfg[S]) (A H : Forms[S]) {Y : Finset Fine[S]} {x : Fine[S]} (hx : x ∈ Y) :
    moveGauge S U₀ A H Y x = pairTransformation S U₀ A H x := ite_eq_left hx

theorem moveGauge_zero (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (Y : Finset Fine[S]) : moveGauge S U₀ A 0 Y = 1 := by
  funext x
  unfold moveGauge
  split_ifs
  exacts [pairTransformation_zero S U₀ A x, rfl]

theorem moveGauge_mem_complexified [NeZero N] {G : GaugeGroup N} {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) {S : SeqDom} (hS : MoveSeq h₀ S) {U₀ : Cfg[S]} {A H : Forms[S]}
    {α : ℝ} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A H α 𝔅) {Y : Finset Fine[S]} (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅) (x : Fine[S]) :
    moveGauge S U₀ A H Y x ∈ G.complexified := by
  unfold moveGauge
  split_ifs with hx
  exacts [(K.holo S hS U₀ A H α 𝔅 hs x (hY x hx)).2, G.complexified.one_mem]

theorem moveGauge_mem_carrier [NeZero N] {G : GaugeGroup N} {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) {S : SeqDom} (hS : MoveSeq h₀ S) {U₀ : Cfg[S]} {A H : Forms[S]}
    {α : ℝ} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A H α 𝔅) {Y : Finset Fine[S]} (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅)
    (hA : ∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → A μ x ∈ G.lie) (hH : ∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → H μ x ∈ G.lie) (x : Fine[S]) : moveGauge S U₀ A H Y x ∈ G.carrier := by
  unfold moveGauge
  split_ifs with hx
  exacts [K.real S hS U₀ A H α 𝔅 hs hA hH x (hY x hx), G.carrier.one_mem]

open Classical in
/-- **The boundary field along a move**: `𝒯_𝐇h` on the sets `Sb (i + 1)` of the bonds on which the term reads it, with the values
of `h` on the other bonds. -/
def moveField (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S]) {j : ℕ} (Sb : ℕ → Set (Fin 4 × Fine[S])) (h : Fin j → Forms[S]) :
    Fin j → Forms[S] :=
  fun i μ x => if (μ, x) ∈ Sb (i + 1) then fieldTransport S U₀ A H i μ (crd S i (S.ef x)) (h i μ x) else h i μ x

/-- **The blocks of a term**: `b` is the order of the block of a site and `s` bounds the size of the form on the block, in the unit of
the block. -/
def BlockSize (S : SeqDom) (H : Forms[S]) (p : BPt S) (t : ℝ) : Prop :=
  ∀ ρ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ ρ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖H ρ x‖ ≤ t

section Bounds

variable [NeZero N] {G : GaugeGroup N} {h₀ : ℕ} {c C : ℝ} {S : SeqDom} {α : ℝ}

/-- `2^{-(n-i)} ≤ 2^{-(j-i)}` for `j ≤ n`. -/
theorem half_pow_anti {i j n : ℕ} (hjn : j ≤ n) : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (j - i) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hjn i)

/-- **`prop:boundary-potentials`(i), the rotation**: if `r` is a rotation for a term at scale `n + 1` with a margin of at most `9/8`, and
on the blocks of the sites of the support in the layer `i` the form has a size `t` with `16Ct ≤ θ_i 2^{-(n-i)}`, then `u_𝐇⁻¹r` is a
rotation for a term at scale `j ≤ n` with either margin. Outside `Ω₁` the transformation is the identity (`hzero`). -/
theorem isRotation_moveRotation {U₀ : Cfg[S]} {A H : Forms[S]} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S)
    {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A H α 𝔅)
    {Ω : ℕ → Finset Fine[S]} {ρ : BoundaryRadii} {j n : ℕ} (hjn : j ≤ n) (hρ : ρ.IsValid j) {Y : Finset Fine[S]} (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅)
    (hsize : ∀ x ∈ Y, ∀ i, 1 ≤ i → i ≤ j → x ∈ Ω i → x ∉ Ω (i + 1) → ∃ p : BPt S, ∃ t : ℝ, 1 ≤ p.val.1 ∧ S.ef x ∈ S.Δy p.val ∧
      0 ≤ t ∧ t ≤ c ∧ BlockSize S H p t ∧ 16 * (C * t) ≤ ρ.rotation i * 2⁻¹ ^ (n - i))
    (hzero : ∀ x ∈ Y, x ∉ Ω 1 → pairTransformation S U₀ A H x = 1)
    {lam : ℝ} (hlam : lam ≤ 9 / 8) {r : Fine[S] → GLN} (hr : IsRotation G Ω ⟨ρ.rotation, lam, ρ.field⟩ (n + 1) Y r) :
    IsRotation G Ω ρ j Y (moveRotation S U₀ A H Y r) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hr x hx
  refine ⟨G.complexified.mul_mem (G.complexified.inv_mem (moveGauge_mem_complexified K hS hs hY x)) h1, fun i hi hij hxi hxi' => ?_⟩
  have h4 := h2 i hi (hij.trans (hjn.trans (Nat.le_succ n))) hxi hxi'
  have hθ := hρ.rotation_mem i hi hij
  set v : ℝ := ρ.rotation i * 2⁻¹ ^ (n - i) with hv
  have hpow : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hv0 : 0 ≤ v := mul_nonneg hθ.1.le (by positivity)
  have hv1 : v ≤ 1 := (mul_le_of_le_one_right hθ.1.le hpow).trans hθ.2
  have hsq : v * v ≤ v := mul_le_of_le_one_left hv0 hv1
  have h5 : AdBound (moveGauge S U₀ A H Y x)⁻¹ (1 + v / 7) := by
    by_cases hxo : x ∈ Ω i
    · obtain ⟨p, t, hp, hxp, ht, htc, hB, hsm⟩ := hsize x hx i hi hij hxo hxi'
      have h3 := (K.size S hS U₀ A H α 𝔅 hs p (mem_of_mem_blockSet (hY x hx) hxp) hp t ht htc hB x hxp).inv
      rw [← moveGauge_of_mem U₀ A H hx] at h3
      have hCt : 0 ≤ C * t := mul_nonneg K.C_pos.le ht
      rw [← hv] at hsm
      refine h3.adBound ?_
      have : (C * t) ^ 2 ≤ C * t * (1 / 16) := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith only [hsm, hv1]) hCt
      linarith only [this, hsm, hCt]
    · obtain rfl : i = 1 := hxi.resolve_left hxo
      rw [moveGauge_of_mem U₀ A H hx, hzero x hx hxo, _root_.inv_one]
      exact adBound_one (by linarith only [hv0])
  have h6 : AdBound (r x) (1 + 9 / 16 * v) := by
    refine h4.mono ?_
    have e : (1 : ℝ) + lam * ρ.rotation i * 2⁻¹ ^ (n + 1 - i) = 1 + lam * v / 2 := by
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, hv]; ring
    have h7 := mul_le_mul_of_nonneg_right hlam hv0
    exact e.le.trans (by linarith only [h7])
  refine (h5.mul (by positivity) (by positivity) h6).mono ?_
  have h7 : v ≤ ρ.rotation i * 2⁻¹ ^ (j - i) := mul_le_mul_of_nonneg_left (half_pow_anti hjn) hθ.1.le
  have hm : (7 / 8 : ℝ) ≤ ρ.margin := by rcases hρ.margin_eq with h | h <;> rw [h]; norm_num
  have h8 : 7 / 8 * v ≤ ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i) := by
    rw [mul_assoc]
    exact mul_le_mul hm h7 hv0 (by linarith only [hm])
  linarith only [h8, hsq, hv0]

/-- **The rotation at an anchor** (`eq:anchor-rotation`): a rotation within `37θ/64` of the identity stays within `θ` of it. -/
theorem anchorBound_moveRotation {U₀ : Cfg[S]} {A H : Forms[S]} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S)
    {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A H α 𝔅) {Y : Finset Fine[S]} {x : Fine[S]} (hxY : x ∈ Y)
    {p : BPt S} (hpB : p ∈ 𝔅) {t θ : ℝ} (hp : 1 ≤ p.val.1) (hx : S.ef x ∈ S.Δy p.val) (ht : 0 ≤ t) (htc : t ≤ c) (hB : BlockSize S H p t)
    (hθ1 : θ ≤ 1) (hsm : 4 * (C * t) ≤ θ) {r : Fine[S] → GLN} (hr : AnchorBound (r x) (37 / 64 * θ)) :
    AnchorBound (moveRotation S U₀ A H Y r x) θ := by
  have h3 := (K.size S hS U₀ A H α 𝔅 hs p hpB hp t ht htc hB x hx).inv
  rw [← moveGauge_of_mem U₀ A H hxY] at h3
  have hCt : 0 ≤ C * t := mul_nonneg K.C_pos.le ht
  have key : ∀ V W : Mat, ∀ a b : ℝ, ‖V - 1‖ ≤ a → ‖W - 1‖ ≤ b → 0 ≤ a → ‖V * W - 1‖ ≤ a + b + a * b :=
    fun V W a b hV hW ha => by
      have e : V * W - 1 = (V - 1) + (W - 1) + (V - 1) * (W - 1) := by noncomm_ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hV hW))
        ((norm_mul_le _ _).trans (mul_le_mul hV hW (norm_nonneg _) ha)))
  have hb : C * t + 37 / 64 * θ + C * t * (37 / 64 * θ) ≤ θ := by
    have := mul_le_mul_of_nonneg_left (show 37 / 64 * θ ≤ 37 / 64 by linarith only [hθ1]) hCt
    linarith only [this, hsm, hCt]
  have hb0 : 0 ≤ 37 / 64 * θ := (norm_nonneg _).trans hr.1
  refine ⟨?_, ?_⟩
  · show ‖(((moveGauge S U₀ A H Y x)⁻¹ * r x : GLN) : Mat) - 1‖ ≤ θ
    rw [Units.val_mul]
    exact (key _ _ _ _ h3.1 hr.1 hCt).trans hb
  · show ‖((((moveGauge S U₀ A H Y x)⁻¹ * r x)⁻¹ : GLN) : Mat) - 1‖ ≤ θ
    rw [mul_inv_rev, Units.val_mul]
    refine (key _ _ _ _ hr.2 h3.2 hb0).trans ((le_of_eq ?_).trans hb)
    ring

/-- **`prop:boundary-potentials`(i), the boundary field**: if `h` is a boundary field for a term at scale `n + 1` with the margin
`1`, and on the two blocks of a bond of `𝖲_{i+1}` the form has a size `t` with `8Ct ≤ 3𝔡_{i+1} 2^{-(n-i)}`, then `𝒯_𝐇h` is a boundary
field for a term at scale `j ≤ n` with either margin. -/
theorem isBoundaryField_moveField {U₀ : Cfg[S]} {A H : Forms[S]} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S)
    {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A H α 𝔅)
    {ρ : BoundaryRadii} {j n : ℕ} (hjn : j ≤ n) (hρ : ρ.IsValid j) (hd : ∀ i, ρ.field i ≤ 1 / 16)
    {Sb : ℕ → Set (Fin 4 × Fine[S])}
    (hsize : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → ∃ (p₁ p₂ : BPt S) (t : ℝ), MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x)) ∧
      0 ≤ t ∧ t ≤ c ∧ (∀ ν z, z ∈ twoBlocks S p₁ p₂ → z + unit _ ν ∈ twoBlocks S p₁ p₂ → vectorBlockSpacing S z * ‖H ν z‖ ≤ t) ∧
      8 * (C * t) ≤ 3 * (ρ.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1))))
    {h : Fin j → Forms[S]} (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → h i μ x ∈ G.lieC ∧
      ‖h i μ x‖ < ρ.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2) :
    IsBoundaryField G ρ j Sb (moveField S U₀ A H Sb h) := by
  intro i μ x hb
  obtain ⟨p₁, p₂, t, hB, ht, htc, hHt, hsm⟩ := hsize i μ x hb
  obtain ⟨h1, h2⟩ := hh i μ x hb
  have hij : (i : ℕ) + 1 ≤ j := i.2
  have hf := hρ.field_mem (i + 1) (Nat.le_add_left 1 i) hij
  set v : ℝ := ρ.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1)) with hv
  have hpow : (2⁻¹ : ℝ) ^ (n + 1 - (i + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2' : ‖h i μ x‖ < ρ.field (i + 1) / 2 + v / 2 := h2.trans_eq (by rw [hv]; ring)
  have hvle : v ≤ ρ.field (i + 1) := mul_le_of_le_one_right hf.1.le hpow
  have h3 : ‖h i μ x‖ ≤ 1 / 16 := by linarith only [h2', hvle, hd (i + 1)]
  obtain ⟨h4, h5, -⟩ := K.field S hS U₀ A H α 𝔅 hs i p₁ p₂ μ _ hB t ht htc hHt _ h1 h3
  have e : moveField S U₀ A H Sb h i μ x = fieldTransport S U₀ A H i μ (crd S i (S.ef x)) (h i μ x) := ite_eq_left hb
  rw [e]
  refine ⟨h5, ?_⟩
  have h6 : ‖fieldTransport S U₀ A H i μ (crd S i (S.ef x)) (h i μ x)‖ ≤ ‖h i μ x‖ + C * t := by
    have h7 := norm_add_le (fieldTransport S U₀ A H i μ (crd S i (S.ef x)) (h i μ x) - h i μ x) (h i μ x)
    rw [sub_add_cancel] at h7
    linarith only [h7, h4]
  have h8 : v ≤ ρ.field (i + 1) * 2⁻¹ ^ (j - (i + 1)) / 2 := by
    have h9 := mul_le_mul_of_nonneg_left (half_pow_anti (i := i + 1) hjn) hf.1.le
    have e1 : v = ρ.field (i + 1) * 2⁻¹ ^ (n - (i + 1)) / 2 := by
      rw [hv, show n + 1 - ((i : ℕ) + 1) = (n - (i + 1)) + 1 by omega, pow_succ]; ring
    rw [e1]
    exact div_le_div_of_nonneg_right h9 (by norm_num)
  have hm : (7 / 8 : ℝ) ≤ ρ.margin := by rcases hρ.margin_eq with h | h <;> rw [h]; norm_num
  have h10 : 7 / 8 * (ρ.field (i + 1) * 2⁻¹ ^ (j - ((i : ℕ) + 1))) ≤ ρ.margin * (ρ.field (i + 1) * 2⁻¹ ^ (j - ((i : ℕ) + 1))) :=
    mul_le_mul_of_nonneg_right hm (mul_nonneg hf.1.le (by positivity))
  have e2 : ρ.field (i + 1) * (1 + ρ.margin * 2⁻¹ ^ (j - ((i : ℕ) + 1))) / 2 =
      ρ.field (i + 1) / 2 + ρ.margin * (ρ.field (i + 1) * 2⁻¹ ^ (j - ((i : ℕ) + 1))) / 2 := by ring
  rw [e2]
  linarith only [h6, h2', hsm, h8, h10]

end Bounds

end CoreLean.WilsonLoop

end
