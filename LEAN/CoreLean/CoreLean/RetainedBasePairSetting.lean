module

public import CoreLean.RetainedRegularPairSetting
public import CoreLean.RetainedLandauBox
public import CoreLean.BaseSetting
public import CoreLean.RetainedBaseFieldBounds

@[expose] public section

/-! The pair setting from local plaquette and current estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge SFBounds LatticePaths BlockHolonomies
  Blocks RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- Each positive domain is a union of cells of the indicated finer grid. -/
def RetainedBaseCells (S : SeqDom) (m : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ m : ℕ) * sp S.L S.k j) ∧
    S.Ω j = ⋃ c ∈ C, cell ((S.L ^ m : ℕ) * sp S.L S.k j) c

/-- The same sequence with a smaller block size and the same separation product. -/
def retainedBaseReblock (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM)
    (hCells : RetainedBaseCells S m) : SeqDom where
  __ := S
  mM := m
  mM_le := hm.trans S.mM_le
  R := S.R * S.L ^ (S.mM - m)
  one_le_R := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  cubes := hCells
  sep := by
    intro j hj hjk h₀ h₁
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    exact S.sep j hj hjk h₀ h₁

section retainedBaseReblock

variable (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)

@[simp] theorem retainedBaseReblock_L : (retainedBaseReblock S m hm hC).L = S.L := rfl

@[simp] theorem retainedBaseReblock_k : (retainedBaseReblock S m hm hC).k = S.k := rfl

@[simp] theorem retainedBaseReblock_mT : (retainedBaseReblock S m hm hC).mT = S.mT := rfl

@[simp] theorem retainedBaseReblock_mM : (retainedBaseReblock S m hm hC).mM = m := rfl

@[simp] theorem retainedBaseReblock_R :
    (retainedBaseReblock S m hm hC).R = S.R * S.L ^ (S.mM - m) := rfl

@[simp] theorem retainedBaseReblock_Ω : (retainedBaseReblock S m hm hC).Ω = S.Ω := rfl

/-- The reblocked sequence has the separation product `R M` of the sequence. -/
theorem retainedBaseReblock_R_mul_pow_mM :
    (retainedBaseReblock S m hm hC).R *
        (retainedBaseReblock S m hm hC).L ^ (retainedBaseReblock S m hm hC).mM =
      S.R * S.L ^ S.mM := by
  rw [retainedBaseReblock_R, retainedBaseReblock_L, retainedBaseReblock_mM, mul_assoc, ← pow_add,
    Nat.sub_add_cancel hm]

/-! The models of the reblocked sequence are those of the sequence: they read the block size and
the separation only through their product `R M`. The reblocked sequence has the fields `L`, `k`,
`m_𝕋` and `Ω` of the sequence definitionally, but its fine-lattice model is not definitionally that
of the sequence, since the field `RM` is `R L^{M - m} L^m` on one side and `R L^M` on the other. -/

local notation "T" => retainedBaseReblock S m hm hC

/-- **The fine-lattice model of the reblocked sequence is that of the sequence**: it reads the
block size and the separation only through their product `R M`. -/
theorem _root_.CoreLean.Lattices.SeqDom.toDomSeq_retainedBaseReblock :
    (T).toDomSeq = S.toDomSeq :=
  Blocks.DomSeq.ext rfl rfl rfl rfl
    (congrArg (fun n : ℕ ↦ (n : ℝ)) (retainedBaseReblock_R_mul_pow_mM S hm hC))

/-- **The continuum model of the reblocked sequence is that of the sequence.** -/
theorem _root_.CoreLean.Lattices.SeqDom.toContSeq_retainedBaseReblock :
    (T).toContSeq = S.toContSeq := by
  unfold SeqDom.toContSeq
  simp only [retainedBaseReblock_R_mul_pow_mM]
  rfl

/-- The embedding of the fine lattice of the reblocked sequence into the torus is that of the
sequence. -/
theorem _root_.CoreLean.Lattices.SeqDom.ef_retainedBaseReblock : (T).ef = S.ef :=
  rfl

/-- The weighted distance `d_F` of the reblocked sequence is that of the sequence. -/
theorem _root_.CoreLean.Lattices.SeqDom.dF_retainedBaseReblock : (T).dF = S.dF := by
  unfold SeqDom.dF
  rw [toContSeq_retainedBaseReblock]
  rfl

/-- The scale map `x ↦ j(x)` of the reblocked sequence is that of the sequence. -/
theorem _root_.CoreLean.Lattices.SeqDom.sc_toDomSeq_retainedBaseReblock :
    (T).toDomSeq.sc = S.toDomSeq.sc := by
  rw [toDomSeq_retainedBaseReblock]
  rfl

/-- The blocks of the reblocked sequence are those of the sequence. -/
theorem _root_.CoreLean.Lattices.SeqDom.blk_toDomSeq_retainedBaseReblock :
    SmallFieldBlocks.Blk (T).toDomSeq = SmallFieldBlocks.Blk S.toDomSeq := by
  rw [toDomSeq_retainedBaseReblock]
  rfl

end retainedBaseReblock

/-- The fine sites within the prescribed radius of the four-spacing
neighbourhood of the Dirichlet domain, measured in the centre's own layer. -/
def RetainedBaseNeighbourhood (S : SeqDom) (m R₁ : ℕ)
    (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ j ≤ S.k, ∀ y ∈ S.Ω j, y ∉ S.Ω (j + 1) →
    (∃ v ∈ ΩD, dist y v ≤ 4 * sp S.L S.k 0) →
    ∀ x, dist (S.ef x) y ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * sp S.L S.k j → x ∈ Z

/-- A physical field represented in units of a₀, with the sum of the
value and covariant first-difference bounds at each site of the neighbourhood. -/
def RetainedBaseComplexBounds (G : GaugeGroup N) (Z : Set Fine)
    (U : Cfg) (X : Forms) (α₁ : ℝ) : Prop :=
  (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → X μ x ∈ G.lieC) ∧
  ∀ x ∈ Z, (∀ μ, x + unit _ μ ∈ Z ∧ x - unit _ μ ∈ Z) →
    let a := (S.L : ℝ)^(S.toDomSeq.sc x)
    ∀ μ ν ξ, a * ‖X μ x‖ +
      a^2 * ‖Ad (U ν x) (X ξ (x + unit _ ν)) - X ξ x‖ ≤ α₁

/-- Extend the locally prescribed gauge field by the identity. -/
def retainedBaseGaugeExtension (Z : Set Fine) (U : Cfg) : Cfg := by
  classical
  exact fun μ x => if x ∈ Z ∧ x + unit _ μ ∈ Z then U μ x else 1

/-- The second-order wide-class regularity and (S1)–(S6) of the
rebased sequence, with the manuscript's two smallness conditions. -/
def RetainedBaseSettingTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ c₅ B₂ : ℝ) : Prop :=
  let R₁ := (P.size.R_sf : ℝ)
  let M₁ := (S.L : ℝ)^P.size.m₁
  let Creg := (1 + R₁ / 5) * B₂ * (S.L : ℝ)^3
  let K₁ := (20 * (S.L : ℝ) + 3 * R₁) * M₁ * (S.L : ℝ)^3
  let K₂ := 30 * (N : ℝ) * (S.L : ℝ)^3 * M₁ * Creg
  let cSet := min (c₅ / K₁) (retainedRegularSettingCutoff P N cPair cAvg c₆ cS / (1 + K₂))
  ∀ (hm : P.size.m₁ ≤ S.mM), 6 * (S.L : ℝ) * R₁ * M₁ ≤ RM →
  ∀ (ΩD : Set Torus), S.Ω 1 ⊆ ΩD →
    (∃ C : Set Torus, C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      ΩD = ⋃ c ∈ C, cell (sM S 0) c) →
  ∀ (Z : Set Fine), RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z →
  ∀ (U : Cfg) (α : ℝ), 0 ≤ α →
    (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U μ x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG Z U α → K₁ * α ≤ c₅ →
  ∃ hCells : RetainedBaseCells S P.size.m₁,
    let T := retainedBaseReblock S P.size.m₁ hm hCells
    let U₀ := retainedBaseGaugeExtension Z U
    let α₀ := Creg * α
    let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * M₁ * α₀
    P.size.R_sf ≤ T.R ∧
    T.toDomSeq.RegWide G P.size.m₁ U₀ α₀ (dirichletRegularSites T ΩD) true ∧
    (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U₀ μ x = U μ x) ∧
    ∀ (_ : S.IsWide ΩD), 16 ≤ ellT S.L S.mT →
      max ϱ (max (S.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (S.L : ℝ) * R₁ * M₁)) ≤ RM →
    ∀ (X : Forms) (α₁ : ℝ), 0 ≤ α₁ → RetainedBaseComplexBounds G Z U X α₁ →
      α + α₁ ≤ cSet →
    let V := AverageHolo.moveC U₀ (truncD T (T.ef ⁻¹' ΩD) X)
    RetainedPairBackgroundSetting (S := T) G ΩD U₀ X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp ∧
    ∀ (J : Forms) (β γ : ℝ), RetainedPairDivergenceSetting (S := T) G V J β γ →
      RetainedPairSetting (S := T) G ΩD U₀ X J P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp β γ

private theorem retained_base_cell_refinement {m j : ℕ} (hm : m ≤ S.mM) (hj : j ≤ S.k)
    (c : Torus) (hc : c ∈ Lat (ellT S.L S.mT) (sM S j)) :
    cell (sM S j) c =
      ⋃ x ∈ Lat (ellT S.L S.mT) ((S.L ^ m : ℕ) * sp S.L S.k j) ∩ cell (sM S j) c,
        cell ((S.L ^ m : ℕ) * sp S.L S.k j) x := by
  have hmT : m ≤ S.mT + (S.k - j) := by have := S.mM_le; omega
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  apply cell_eq_biUnion (M := 2 * S.L ^ (S.mT + (S.k - j) - m))
    (H := Blocks.half S.L (S.mM - m))
  · push_cast
    exact mul_pos (pow_pos hL _) (Lattices.sp_pos S.Lpos _)
  · exact Nat.mul_pos (by decide) (pow_pos S.Lpos _)
  · rw [ellT_eq S.Lpos hj]
    push_cast
    have hpow : (S.L : ℝ)^(S.mT + (S.k - j) - m) * (S.L : ℝ)^m =
        (S.L : ℝ)^(S.mT + (S.k - j)) := by
      rw [← pow_add, Nat.sub_add_cancel hmT]
    rw [← hpow]
    ring
  · rw [Blocks.two_half_add_one S.L_odd]
    unfold sM
    push_cast
    have hpow : (S.L : ℝ)^(S.mM - m) * (S.L : ℝ)^m = (S.L : ℝ)^S.mM := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [← hpow]
    ring
  · exact hc

/-- Refine the grids of all positive domains while retaining their sets. -/
theorem retained_base_cells {m : ℕ} (hm : m ≤ S.mM) : RetainedBaseCells S m := by
  intro j hj hjk
  obtain ⟨C, hC, hΩ⟩ := S.cubes j hj hjk
  let a := (S.L ^ m : ℕ) * sp S.L S.k j
  let C' := ⋃ c ∈ C, Lat (ellT S.L S.mT) a ∩ cell (sM S j) c
  refine ⟨C', ?_, ?_⟩
  · intro z hz
    obtain ⟨_, _, hz⟩ := Set.mem_iUnion₂.mp hz
    exact hz.1
  · ext z
    rw [hΩ]
    dsimp only [C']
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
    constructor
    · rintro ⟨c, hc, hz⟩
      change z ∈ cell (sM S j) c at hz
      have hcell := retained_base_cell_refinement hm hjk c (hC hc)
      rw [hcell] at hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨x, ⟨c, hc, hx⟩, hzx⟩
    · rintro ⟨x, ⟨c, hc, hx⟩, hzx⟩
      refine ⟨c, hc, ?_⟩
      change z ∈ cell (sM S j) c
      rw [retained_base_cell_refinement hm hjk c (hC hc)]
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hzx⟩

/-- An aligned lift cube is already a box of cells of its own grid. -/
theorem retained_base_cover_grid {m j s : ℕ} (c : Blocks.Zp)
    (hc : S.toDomSeq.LiftCube m j (20 * S.L * S.L^m * S.L^j) c s) :
    ∃ (B : CoverGridBox) (M' : ℕ),
      B.fineSites (S.L^(m + j)) 0 = Blocks.Box c s ∧
      (∀ μ, B.cells μ * S.L^m = M') ∧ M' * S.L^j = s := by
  obtain ⟨hAlign, hDiv, hLo, _, _, _⟩ := hc
  let w := S.L^(m + j)
  let t := s / w
  have hw : 0 < w := pow_pos S.Lpos _
  change S.L ^ (j + m) ∣ s at hDiv
  change 10 * S.L ^ m * S.L ^ j ≤ s at hLo
  have ht : w * t = s := by
    exact Nat.mul_div_cancel' (by simpa only [w, Nat.add_comm m j] using hDiv)
  have htpos : 0 < t := by
    have hs : 0 < s := (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos S.Lpos m))
      (pow_pos S.Lpos j)).trans_le hLo
    by_contra h
    have : t = 0 := Nat.eq_zero_of_not_pos h
    rw [this, mul_zero] at ht
    omega
  let B : CoverGridBox := ⟨
    fun μ => (c μ + Blocks.half S.L (m + j)) / (w : ℤ), fun _ => t, fun _ => htpos⟩
  refine ⟨B, t * S.L^m, ?_, fun _ => rfl, ?_⟩
  · have hOdd := Blocks.two_half_add_one S.L_odd (m + j)
    have hHalf : w / 2 = Blocks.half S.L (m + j) := by
      change 2 * Blocks.half S.L (m + j) + 1 = w at hOdd
      omega
    have hFirst (μ : Fin 4) : (w : ℤ) * B.firstCell μ = c μ + Blocks.half S.L (m + j) := by
      have hm : (c μ + Blocks.half S.L (m + j)) % (w : ℤ) = 0 := by
        change (c μ + Blocks.half S.L (m + j)) % ((S.L^(m + j) : ℕ) : ℤ) = 0
        push_cast
        have h := hAlign μ
        change (c μ + Blocks.half S.L (j + m)) % (S.L ^ (j + m) : ℤ) = 0 at h
        simpa only [Nat.add_comm m j] using h
      have h := Int.mul_ediv_add_emod (c μ + Blocks.half S.L (m + j)) (w : ℤ)
      rw [hm, add_zero] at h
      exact h
    have hW : (2 * (Blocks.half S.L (m + j) : ℤ) + 1 : ℤ) = w := by
      exact_mod_cast hOdd
    have hS : (w : ℤ) * (t : ℤ) = s := by exact_mod_cast ht
    ext x
    change (∀ μ, (w : ℤ) * B.firstCell μ - (w / 2 : ℕ) - (0 : ℕ) ≤ x μ ∧
      x μ ≤ (w : ℤ) * (B.firstCell μ + (t : ℤ) - 1) + (w / 2 : ℕ) + (0 : ℕ)) ↔
      ∀ μ, c μ ≤ x μ ∧ x μ < c μ + s
    simp only [Nat.cast_zero, sub_zero, add_zero, hHalf, mul_sub, mul_add, mul_one, hFirst, hS]
    exact forall_congr' fun μ => by omega
  · rw [mul_assoc, ← pow_add, mul_comm t]
    exact ht

private theorem retained_base_box_close (B : CoverGridBox) {w d : ℕ}
    {x : CoverSite} (hx : x ∈ B.fineSites w d) :
    ∃ y ∈ B.fineSites w 0, Blocks.supZ x y ≤ d := by
  let lo (μ : Fin 4) := (w : ℤ) * B.firstCell μ - (w / 2 : ℕ)
  let hi (μ : Fin 4) := (w : ℤ) * (B.firstCell μ + B.cells μ - 1) + (w / 2 : ℕ)
  have hle (μ) : lo μ ≤ hi μ := by
    have hCells : (1 : ℤ) ≤ (B.cells μ : ℤ) := by exact_mod_cast B.cells_pos μ
    have hp : 0 ≤ (w : ℤ) * ((B.cells μ : ℤ) - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hCells)
    have hHalf : (0 : ℤ) ≤ (w / 2 : ℕ) := Nat.cast_nonneg _
    dsimp only [lo, hi]
    nlinarith only [hp, hHalf]
  let y (μ : Fin 4) := max (lo μ) (min (hi μ) (x μ))
  refine ⟨y, ?_, ?_⟩
  · intro μ
    change lo μ - (0 : ℕ) ≤ y μ ∧ y μ ≤ hi μ + (0 : ℕ)
    simpa only [Nat.cast_zero, sub_zero, add_zero] using
      And.intro (le_max_left (lo μ) (min (hi μ) (x μ)))
        (max_le (hle μ) (min_le_left (hi μ) (x μ)))
  · unfold Blocks.supZ
    refine Finset.sup_le fun μ _ => ?_
    have hClamp (l h z : ℤ) (hlh : l ≤ h) (hl : l - (d : ℤ) ≤ z) (hu : z ≤ h + (d : ℤ)) :
        (z - max l (min h z)).natAbs ≤ d := by
      simp only [max_def, min_def]
      split_ifs <;> omega
    exact hClamp (lo μ) (hi μ) (x μ) (hle μ) (hx μ).1 (hx μ).2

/-- Reducing a cover displacement to the fine torus cannot increase its distance. -/
theorem retained_base_cover_dist (x y : Blocks.Zp) :
    dist (S.ef (Blocks.proj x)) (S.ef (Blocks.proj y)) ≤
      (Blocks.supZ x y : ℝ) * sp S.L S.k 0 := by
  rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  have h := Blocks.dinf_proj_le (N := SequenceAverages.N0 S) x y
  have h' : (Blocks.dinf (Blocks.proj (N := SequenceAverages.N0 S) x) (Blocks.proj y) : ℝ) ≤
      Blocks.supZ x y := by exact_mod_cast h
  simpa only [sp, pow_zero, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_right h' (eta_pos (k := S.k) S.Lpos).le

/-- The expanded cover box lies in the prescribed neighbourhood and
never enters a layer below j minus one. -/
theorem retained_base_cover_region {R₁ j s : ℕ} {B : CoverGridBox} {c : Blocks.Zp}
    (hj : j ≤ S.k) (hR : 21 * S.L ≤ R₁)
    (hRM : 6 * (S.L : ℝ) * R₁ * (S.L : ℝ)^S.mM ≤ RM)
    (ΩD : Set Torus) (hΩ : S.Ω 1 ⊆ ΩD) (Z : Set Fine)
    (hZ : RetainedBaseNeighbourhood S S.mM R₁ ΩD Z)
    (hc : S.toDomSeq.LiftCube S.mM j (20 * S.L * S.L^S.mM * S.L^j) c s)
    (hC : B.fineSites (S.L^(S.mM + j)) 0 = Blocks.Box c s)
    (hReg : ∀ z ∈ Blocks.Box c s, Blocks.proj z ∈ dirichletRegularSites S ΩD) :
    ∀ x ∈ B.fineSites (S.L^(S.mM + j)) (R₁ * S.L^(S.mM + j)),
      Blocks.proj x ∈ Z ∩ S.toDomSeq.Ω (j - 1) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRpos : 0 ≤ (R₁ : ℝ) := Nat.cast_nonneg _
  let a (i : ℕ) := (S.L : ℝ)^S.mM * sp S.L S.k i
  have hapos (i : ℕ) : 0 ≤ a i := by
    dsimp only [a]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Lattices.sp_pos S.Lpos _).le
  have ha {i i' : ℕ} (h : i ≤ i') : a i ≤ a i' := by
    change (S.L : ℝ)^S.mM * ((S.L : ℝ)^i * eta S.L S.k) ≤
      (S.L : ℝ)^S.mM * ((S.L : ℝ)^i' * eta S.L S.k)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL h) (eta_pos S.Lpos).le)
      (pow_nonneg (Nat.cast_nonneg _) _)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := retained_base_box_close B hx
  rw [hC] at hy
  have hY : S.ef (Blocks.proj y) ∈ S.Ω j := (hc.2.2.2.2.1 y hy).1
  have hDist : dist (S.ef (Blocks.proj x)) (S.ef (Blocks.proj y)) ≤ (R₁ : ℝ) * a j := by
    refine (retained_base_cover_dist (S := S) x y).trans ?_
    have hCast : (Blocks.supZ x y : ℝ) ≤ (R₁ : ℝ) * (S.L : ℝ)^(S.mM + j) := by
      exact_mod_cast hxy
    calc
      _ ≤ (R₁ : ℝ) * (S.L : ℝ)^(S.mM + j) * sp S.L S.k 0 :=
        mul_le_mul_of_nonneg_right hCast (Lattices.sp_pos S.Lpos _).le
      _ = (R₁ : ℝ) * a j := by simp only [a, sp, pow_zero, one_mul, pow_add]; ring
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hjPos
    · obtain ⟨i, hi, z, hz, hzΩ, hyz⟩ := hReg y hy
      apply hZ i hi z hz.1.1 hz.2 hzΩ
      have hYZ : dist (S.ef (Blocks.proj y)) z ≤ 20 * a i := by
        simpa only [a, sM, Nat.cast_pow] using hyz
      have hAi := mul_le_mul_of_nonneg_left (ha (Nat.zero_le i)) hRpos
      have hNonneg := mul_nonneg hRpos (hapos i)
      exact (dist_triangle _ _ _).trans (by nlinarith only [hDist, hYZ, hAi, hNonneg])
    · have hyD : S.ef (Blocks.proj y) ∈ ΩD := hΩ (S.Ω_anti hjPos hY)
      obtain ⟨i, ⟨hi, hyi, hynext⟩, _⟩ := S.layers_cover (S.ef (Blocks.proj y))
      have hji : j ≤ i := by
        by_contra! h
        exact hynext (S.Ω_anti h hY)
      apply hZ i hi (S.ef (Blocks.proj y)) hyi hynext
        ⟨S.ef (Blocks.proj y), hyD,
          by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
      have hCoeff : (R₁ : ℝ) ≤ 20 + 5 * (R₁ : ℝ) := by linarith
      have hh := hDist.trans ((mul_le_mul_of_nonneg_left (ha hji) hRpos).trans
        (mul_le_mul_of_nonneg_right hCoeff (hapos i)))
      simpa only [a, mul_assoc] using hh
  · rcases Nat.eq_zero_or_pos j with rfl | hjPos
    · change S.ef (Blocks.proj x) ∈ S.Ω 0
      rw [S.Ω_zero]
      trivial
    · by_contra hx'
      have hY' : Blocks.proj y ∈ S.toDomSeq.Ω ((j - 1) + 1) := by
        rw [Nat.sub_add_cancel hjPos]
        exact hY
      have hs := S.toDomSeq.sep_lift (j - 1) hx' hY'
      have hβ : RM * (S.L : ℝ)^(j - 1) <
          (R₁ : ℝ) * (S.L : ℝ)^(S.mM + j) := by
        have hxy' : (Blocks.supZ x y : ℝ) ≤ (R₁ : ℝ) * (S.L : ℝ)^(S.mM + j) := by
          exact_mod_cast hxy
        exact hs.trans_le hxy'
      have hMul := mul_le_mul_of_nonneg_right hRM
        (pow_nonneg (Nat.cast_nonneg (α := ℝ) S.L) (j - 1))
      have hpow : (S.L : ℝ)^j = (S.L : ℝ)^(j - 1) * S.L := by
        nth_rw 1 [← Nat.sub_add_cancel hjPos]
        rw [pow_succ]
      rw [pow_add, hpow] at hβ
      have hNonneg : 0 ≤ (R₁ : ℝ) * (S.L : ℝ)^S.mM * (S.L : ℝ)^(j - 1) * S.L := by positivity
      nlinarith only [hβ, hMul, hNonneg]

/-- Pulling a torus configuration back to the covering lattice preserves its plaquettes. -/
theorem retained_base_cover_plaquette (U : Cfg) (μ ν : Fin 4) (x : CoverSite) :
    coverPlaquette (fun d z => U d (reduceCover (SequenceAverages.N0 S) z)) μ ν x =
      plaq U μ ν (reduceCover (SequenceAverages.N0 S) x) := by
  simp only [coverPlaquette, plaq_eq, zero_add, coverStencil_zero, coverStencil_unit,
    reduceCover_step]

/-- Pulling a torus configuration back to the covering lattice preserves its current. -/
theorem retained_base_cover_current {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg) (μ : Fin 4) (x : CoverSite) :
    coverCurrent hG (a0 S) (fun d z => U d (reduceCover (SequenceAverages.N0 S) z)) μ x =
      current (a0 S : ℂ) hG U μ (reduceCover (SequenceAverages.N0 S) x) := by
  let W := fun d z => U d (reduceCover (SequenceAverages.N0 S) z)
  unfold coverCurrent current Ds2
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hν
  · have hMinus : plaq (coverStencil W x) ν μ (-unit 8 ν) =
        coverPlaquette W ν μ (x - coverUnit ν) := by
      simp [coverPlaquette, plaq_eq, coverStencil_zero, coverStencil_unit,
        coverStencil_minus_unit, coverStencil_minus_add, sub_add_cancel]
    change Dbw (a0 S : ℂ) (coverStencil W x) ν (fun z => curv (a0 S : ℂ) hG (coverStencil W x) ν μ z) 0 =
      Dbw (a0 S : ℂ) U ν (fun z => curv (a0 S : ℂ) hG U ν μ z) (reduceCover _ x)
    simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, zero_sub, curv,
      coverStencil_minus_unit, hMinus, W, retained_base_cover_plaquette, reduceCover_sub,
      reduceCover_unit]
    rw [← retained_base_cover_plaquette U ν μ x]
    rfl
  · rfl

private theorem retained_base_cover_plaquette_mem {P : Set CoverSite} {D : Set Fine}
    (hP : ∀ x ∈ P, reduceCover (SequenceAverages.N0 S) x ∈ D)
    {μ ν : Fin 4} {x : CoverSite} (hx : CoverPlaqIn P μ ν x) :
    PlaqIn D μ ν (reduceCover (SequenceAverages.N0 S) x) := by
  obtain ⟨hx, hxμ, hxν, hxμν⟩ := hx
  exact ⟨hP _ hx, by simpa only [reduceCover_step] using hP _ hxμ,
    by simpa only [reduceCover_step] using hP _ hxν,
    by simpa only [reduceCover_step] using hP _ hxμν⟩

/-- The retained scaled plaquette and current bounds on a covering region. -/
theorem retained_base_cover_field_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {Z : Set Fine} {P : Set CoverSite} {U : Cfg} {α : ℝ} (hα : 0 ≤ α)
    (hField : RetainedBaseFieldBounds (S := S) hG Z U α)
    {j : ℕ} (hj : j ≤ S.k)
    (hP : ∀ x ∈ P, reduceCover (SequenceAverages.N0 S) x ∈ Z ∩ S.toDomSeq.Ω (j - 1)) :
    let W := fun μ x => U μ (reduceCover (SequenceAverages.N0 S) x)
    let a := sp S.L S.k j
    let b := (S.L : ℝ)^3 * α
    (∀ μ ν x, μ ≠ ν → CoverPlaqIn P μ ν x →
      hs ((coverPlaquette W μ ν x : Mat) - 1) ≤ b * (a0 S / a)^2) ∧
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P →
      (∀ ν, ν ≠ μ → CoverPlaqIn P ν μ x ∧ CoverPlaqIn P ν μ (x - coverUnit ν)) →
      ‖coverCurrent hG (a0 S) W μ x‖ ≤ b / a^3) := by
  intro W a b
  let a' := sp S.L S.k (j - 1)
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have ha' : 0 < a' := Lattices.sp_pos S.Lpos _
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSpacing : a ≤ (S.L : ℝ) * a' := by
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact le_mul_of_one_le_left ha.le hL
    · calc
        a = sp S.L S.k ((j - 1) + 1) := by rw [Nat.sub_add_cancel hj']
        _ = (S.L : ℝ) * a' := by dsimp only [a', sp]; rw [pow_succ]; ring
        _ ≤ _ := le_rfl
  have hA0 : 0 ≤ a0 S := (eta_pos S.Lpos).le
  have hRatio : a0 S / a' ≤ (S.L : ℝ) * (a0 S / a) := by
    apply (div_le_iff₀ ha').2
    have hh := mul_le_mul_of_nonneg_left hSpacing (div_nonneg hA0 ha.le)
    calc
      a0 S = a0 S / a * a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ a0 S / a * ((S.L : ℝ) * a') := hh
      _ = _ := by ring
  obtain ⟨hPlaq, hCurrent⟩ := hField (j - 1) ((Nat.sub_le _ _).trans hj)
  refine ⟨?_, ?_⟩
  · intro μ ν x _ hx
    have hX := hPlaq μ ν (reduceCover _ x) (retained_base_cover_plaquette_mem hP hx)
    have hEq := retained_base_cover_plaquette (S := S) U μ ν x
    change coverPlaquette W μ ν x = _ at hEq
    rw [hEq]
    refine hX.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hA0 ha'.le) hRatio 2) hα).trans ?_)
    have hL₂ : (S.L : ℝ)^2 ≤ (S.L : ℝ)^3 := pow_le_pow_right₀ hL (by decide)
    rw [mul_pow]
    calc
      α * ((S.L : ℝ)^2 * (a0 S / a)^2) = α * (S.L : ℝ)^2 * (a0 S / a)^2 := by ring
      _ ≤ α * (S.L : ℝ)^3 * (a0 S / a)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂ hα) (sq_nonneg _)
      _ = _ := by dsimp only [b]; ring
  · intro μ x hx hx' hSix
    have hZX := hP x hx
    have hZY : reduceCover (SequenceAverages.N0 S) x + unit _ μ ∈ Z ∩ S.toDomSeq.Ω (j - 1) := by
      simpa only [reduceCover_step] using hP _ hx'
    have hSix' : SupportCont.Six (PlaqIn Z) μ (reduceCover (SequenceAverages.N0 S) x) := by
      intro ν hν
      obtain ⟨h₁, h₂⟩ := hSix ν hν
      have hPZ : ∀ x ∈ P, reduceCover (SequenceAverages.N0 S) x ∈ Z := fun z hz => (hP z hz).1
      exact ⟨retained_base_cover_plaquette_mem hPZ h₁,
        by simpa only [reduceCover_sub, reduceCover_unit] using
          retained_base_cover_plaquette_mem hPZ h₂⟩
    have hB := hCurrent μ (reduceCover _ x) hZX hZY hSix'
    have hEq := retained_base_cover_current (S := S) hG U μ x
    change coverCurrent hG (a0 S) W μ x = _ at hEq
    rw [hEq]
    apply (le_div_iff₀ (pow_pos ha 3)).2
    refine (mul_le_mul hB (pow_le_pow_left₀ ha.le hSpacing 3)
      (pow_nonneg ha.le _) (div_nonneg hα (pow_nonneg ha'.le _))).trans_eq ?_
    dsimp only [b]
    rw [mul_pow]
    change α / a'^3 * ((S.L : ℝ)^3 * a'^3) = (S.L : ℝ)^3 * α
    field_simp [ha'.ne']

private theorem retained_base_cover_differences (b : ℂ)
    (A : Fin 4 → CoverSite → Mat) (μ : Fin 4) (x : CoverSite) :
    (∀ ν, Dfw b RelativeAverage.oneC ν ((coverStencil A x) μ) 0 =
      b⁻¹ • (A μ (x + Blocks.DomSeq.ez ν) - A μ x)) ∧
    Ds2 b RelativeAverage.oneC (D1 b RelativeAverage.oneC (coverStencil A x)) μ 0 =
      (b⁻¹)^2 • Blocks.DomSeq.DsDA A μ x := by
  constructor
  · intro ν
    simp only [Dfw, RelativeAverage.oneC, Ad_one, zero_add, coverStencil_zero, coverStencil_unit,
      coverUnit, Blocks.DomSeq.ez]
  · unfold Ds2 Blocks.DomSeq.DsDA
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν = μ
    · simp [hν, Blocks.DomSeq.DA]
    · simp only [ite_eq_left hν, Dbw, Config.val, Bool.false_eq_true, ite_false,
        RelativeAverage.oneC, inv_one, Ad_one, zero_sub, D1, Dfw, zero_add, sub_add_cancel,
        coverStencil_zero, coverStencil_unit, coverStencil_minus_unit, coverStencil_minus_add,
        Blocks.DomSeq.DA, coverUnit, Blocks.DomSeq.ez, ← smul_sub, smul_smul, pow_two]

theorem retained_base_cover_log_bounds (P : Set CoverSite) (j : ℕ) (K : ℝ)
    (A : Fin 4 → CoverSite → Mat)
    (hA : CoverGaugeBounds P (a0 S) (sp S.L S.k j) K A) :
    let B := fun μ x => (a0 S : ℂ) • A μ x
    ∀ μ x, x ∈ P →
      (S.L : ℝ)^j * ‖B μ x‖ ≤ K ∧
      (∀ ν, ((S.L : ℝ)^j)^2 * ‖B μ (x + Blocks.DomSeq.ez ν) - B μ x‖ ≤ K) ∧
      ((S.L : ℝ)^j)^3 * ‖Blocks.DomSeq.DsDA B μ x‖ ≤ K := by
  intro B μ x hx
  let q := (S.L : ℝ)^j
  have ha : 0 < a0 S := eta_pos S.Lpos
  have hNorm : ‖(a0 S : ℂ)‖ = a0 S := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  obtain ⟨hv, hf, hs, _⟩ := hA μ x hx
  obtain ⟨hfw, hds⟩ := retained_base_cover_differences (a0 S : ℂ) A μ x
  change (q * a0 S) * ‖A μ x‖ ≤ K at hv
  refine ⟨?_, ?_, ?_⟩
  · simpa only [B, norm_smul, hNorm, mul_assoc] using hv
  · intro ν
    have hh := hf ν
    rw [hfw ν, norm_smul, norm_inv, hNorm] at hh
    change (q * a0 S)^2 *
      ((a0 S)⁻¹ * ‖A μ (x + Blocks.DomSeq.ez ν) - A μ x‖) ≤ K at hh
    simp only [B, ← smul_sub, norm_smul, hNorm]
    exact (show q^2 * (a0 S * ‖A μ (x + Blocks.DomSeq.ez ν) - A μ x‖) =
        (q * a0 S)^2 * ((a0 S)⁻¹ * ‖A μ (x + Blocks.DomSeq.ez ν) - A μ x‖) by
      field_simp [ha.ne']).le.trans hh
  · rw [hds, norm_smul, norm_pow, norm_inv, hNorm] at hs
    change (q * a0 S)^3 * ((a0 S)⁻¹ ^ 2 * ‖Blocks.DomSeq.DsDA A μ x‖) ≤ K at hs
    have hLinear : Blocks.DomSeq.DsDA B μ x = (a0 S : ℂ) • Blocks.DomSeq.DsDA A μ x := by
      simp only [B, Blocks.DomSeq.DsDA, Blocks.DomSeq.DA, ← smul_sub, Finset.smul_sum]
    rw [hLinear, norm_smul, hNorm]
    exact (show q^3 * (a0 S * ‖Blocks.DomSeq.DsDA A μ x‖) =
        (q * a0 S)^3 * ((a0 S)⁻¹ ^ 2 * ‖Blocks.DomSeq.DsDA A μ x‖) by
      field_simp [ha.ne']).le.trans hs

/-- The neighbourhood contains each fine stencil within two steps of an operator site. -/
theorem retained_base_near_sites_two {m R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine)
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) :
    ∀ x ∈ nearD S (S.ef ⁻¹' ΩD), ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Z := by
  intro x hx z hz
  obtain ⟨y, hy, hxy⟩ := hx
  let j := S.toDomSeq.sc y
  have hy' : S.ef y ∈ ΩD := hy
  apply hZ j (S.toDomSeq.sc_le y) (S.ef y) (S.toDomSeq.mem_sc y)
    (S.toDomSeq.not_mem_sc_succ y)
    ⟨S.ef y, hy', by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
  have hzy : Blocks.dinf z y ≤ 3 := (Blocks.dinf_triangle z x y).trans (Nat.add_le_add hz hxy)
  have hzR : (Blocks.dinf z y : ℝ) ≤ 3 := by exact_mod_cast hzy
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRadius : (3 : ℝ) ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * (S.L : ℝ)^j := calc
    _ ≤ 20 + 5 * (R₁ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R₁]
    _ ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  unfold sp
  rw [← mul_assoc]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (hzR.trans hRadius) (eta_pos (k := S.k) S.Lpos).le

private theorem retained_base_near_sites {m R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine)
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) :
    ∀ x ∈ nearD S (S.ef ⁻¹' ΩD), ∀ z, Blocks.dinf z x ≤ 1 → z ∈ Z :=
  fun x hx z hz => retained_base_near_sites_two ΩD Z hZ x hx z (hz.trans (by decide))

private theorem retained_base_extension_mem {G : GaugeGroup N} (Z : Set Fine) (U : Cfg)
    (hU : ∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U μ x ∈ G.carrier) :
    LatticeKappa.IsGField G (retainedBaseGaugeExtension Z U) := by
  intro μ x
  classical
  change (if x ∈ Z ∧ x + unit _ μ ∈ Z then U μ x else 1) ∈ G.carrier
  split_ifs with h
  · exact hU μ x h.1 h.2
  · exact G.carrier.one_mem

private theorem retained_base_extension_agree (Z : Set Fine) (U : Cfg)
    (μ : Fin 4) (x : Fine) (hx : x ∈ Z) (hx' : x + unit _ μ ∈ Z) :
    retainedBaseGaugeExtension Z U μ x = U μ x := by
  classical
  exact if_pos ⟨hx, hx'⟩

/-- The local physical complex bounds imply the regularity conditions on
all the fine bonds used by the retained operators. -/
theorem retained_base_complex_regular {G : GaugeGroup N} {m R₁ : ℕ} (ΩD : Set Torus)
    (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z)
    (U : Cfg) (X : Forms) {α₁ : ℝ} (hX : RetainedBaseComplexBounds G Z U X α₁) :
    let E := nearD S (S.ef ⁻¹' ΩD)
    (∀ μ x, x ∈ E → X μ x ∈ G.lieC) ∧
      RegCovFieldOn S E (retainedBaseGaugeExtension Z U) X α₁ := by
  intro E
  have hNear := retained_base_near_sites (S := S) ΩD Z hZ
  have here (x : Fine) (hx : x ∈ E) : x ∈ Z :=
    hNear x hx x ((dinf_self'' S x).le.trans (by decide))
  have step (x : Fine) (hx : x ∈ E) (μ : Fin 4) : x + unit _ μ ∈ Z :=
    hNear x hx _ (dinf_add_unit x μ)
  have backward (x : Fine) (hx : x ∈ E) (μ : Fin 4) : x - unit _ μ ∈ Z :=
    hNear x hx _ (dinf_sub_unit x μ)
  have hBound (x : Fine) (hx : x ∈ E) :=
    hX.2 x (here x hx) (fun μ => ⟨step x hx μ, backward x hx μ⟩)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  refine ⟨(fun μ x hx => hX.1 μ x (here x hx) (step x hx μ)), ⟨?_, ?_⟩⟩
  · intro j μ x hx hΩ _
    have hi := (S.toDomSeq.mem_iff x j).mp hΩ
    have hScale := pow_le_pow_right₀ hL hi
    have hB := hBound x hx μ μ μ
    have hNonneg : 0 ≤ ((S.L : ℝ)^S.toDomSeq.sc x)^2 *
        ‖Ad (U μ x) (X μ (x + unit _ μ)) - X μ x‖ := by positivity
    exact (mul_le_mul_of_nonneg_right hScale (norm_nonneg _)).trans
      ((le_add_of_nonneg_right hNonneg).trans hB)
  · intro j μ ν x hx _ hΩ _ _ _
    have hi := (S.toDomSeq.mem_iff x j).mp hΩ
    have hScale := pow_le_pow_right₀ hL hi
    have hScale₂ := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _) hScale 2
    rw [retained_base_extension_agree Z U μ x (here x hx) (step x hx μ)]
    have hB := hBound x hx ν μ ν
    have hNonneg : 0 ≤ (S.L : ℝ)^S.toDomSeq.sc x * ‖X ν x‖ := by positivity
    exact (mul_le_mul_of_nonneg_right hScale₂ (norm_nonneg _)).trans
      ((le_add_of_nonneg_left hNonneg).trans hB)

theorem retained_base_grid_dirichlet {m : ℕ} (hm : m ≤ S.mM)
    (hCells : RetainedBaseCells S m) (ΩD : Set Torus)
    (hGrid : ∃ C : Set Torus, C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      ΩD = ⋃ c ∈ C, cell (sM S 0) c) :
    let T := retainedBaseReblock S m hm hCells
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R), GridDirichlet T hM hR ΩD := by
  intro T hM hR
  obtain ⟨C, hC, hΩ⟩ := hGrid
  refine Or.inr fun y hy => ?_
  rw [hΩ] at hy
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
  have hRef := retained_base_cell_refinement hm (Nat.zero_le S.k) c (hC hc)
  rw [hRef] at hyc
  obtain ⟨z, ⟨hLat, hz⟩, hyz⟩ := Set.mem_iUnion₂.mp hyc
  have hLat' := hLat
  choose g hg using hLat
  have hCentre : qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (toScales T hM hR).s 0) = z := by
    funext i
    exact (hg i).symm
  refine ⟨g, ?_⟩
  rw [hCentre]
  refine ⟨hyz, fun x hx => ?_⟩
  rw [hΩ]
  refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  rw [hRef]
  exact Set.mem_iUnion₂.mpr ⟨z, ⟨hLat', hz⟩, hx⟩

/-- The chosen physical box-gauge bound, with constants fixed before the domain sequence. -/
def RetainedBaseBoxGaugeAt {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (c₅ B₂ : ℝ) : Prop :=
  ∀ k j : ℕ, j ≤ k → ∀ (B : CoverGridBox) (M' : ℕ),
  (∀ μ, B.cells μ * L ^ m₁ ≤ M') → (∃ μ, B.cells μ * L ^ m₁ = M') →
  let width := L ^ (m₁ + j)
  let P := B.fineSites width 0
  let Pe := B.fineSites width (R₁ * width)
  let a₀ := eta L k
  let a := sp L k j
  ∀ (U₀ : Fin 4 → CoverSite → Matˣ) (α₀ : ℝ), 0 ≤ α₀ → (M' : ℝ) * α₀ ≤ c₅ →
  (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe → U₀ μ x ∈ G.carrier) →
  (∀ μ ν x, μ ≠ ν → CoverPlaqIn Pe μ ν x →
    hs ((coverPlaquette U₀ μ ν x : Mat) - 1) ≤ α₀ * (a₀ / a) ^ 2) →
  (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe →
    (∀ ν, ν ≠ μ → CoverPlaqIn Pe μ ν x ∧ CoverPlaqIn Pe μ ν (x - coverUnit ν)) →
    ‖coverCurrent hG a₀ U₀ μ x‖ ≤ α₀ / a ^ 3) →
  ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
    (∀ x ∈ Pe, u x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
    (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe →
      (u x)⁻¹ * U₀ μ x * u (x + coverUnit μ) = expU (Complex.I • ((a₀ : ℂ) • A μ x))) ∧
    CoverGaugeBounds P a₀ a (B₂ * M' * α₀) A

/-- Assemble the base setting from fixed physical box-gauge constants. -/
theorem retained_base_pair_setting_of_box_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ)
    (hcAvg : 0 < cAvg) {c₅ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf c₅ B₂) :
    RetainedBaseSettingTheorem (S := S) hG P cPair cAvg c₆ cS θ ϱ c₅ B₂ := by
  have hRge := P.size.R_sf_ge
  unfold RetainedBaseSettingTheorem
  intro R₁ M₁ Creg K₁ K₂ cSet hm hRM ΩD hΩ hGrid Z hZ U α hα hU hField hSmall
  let hCells := retained_base_cells (S := S) hm
  let T := retainedBaseReblock S P.size.m₁ hm hCells
  let U₀ := retainedBaseGaugeExtension Z U
  let α₀ := Creg * α
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hRnonneg : 0 ≤ R₁ := Nat.cast_nonneg _
  have hCreg : 0 ≤ Creg := by dsimp only [Creg]; positivity
  have hα₀ : 0 ≤ α₀ := mul_nonneg hCreg hα
  have hProduct : T.R * T.L^T.mM = S.R * S.L^S.mM := by
    change S.R * S.L^(S.mM - P.size.m₁) * S.L^P.size.m₁ = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hProduct' : (T.R : ℝ) * M₁ = RM := by
    change (T.R : ℝ) * (T.L : ℝ)^T.mM = RM
    exact_mod_cast hProduct
  have hSep : P.size.R_sf ≤ T.R := by
    have hT : 6 * (S.L : ℝ) * R₁ ≤ (T.R : ℝ) :=
      le_of_mul_le_mul_right (hRM.trans_eq hProduct'.symm) (pow_pos hLp _)
    have hTR : R₁ ≤ (T.R : ℝ) := (by nlinarith : R₁ ≤ 6 * (S.L : ℝ) * R₁).trans hT
    change (P.size.R_sf : ℝ) ≤ (T.R : ℝ) at hTR
    exact_mod_cast hTR
  have hExt := retained_base_extension_agree (S := S) Z U
  have hReg₂ : T.toDomSeq.RegWide G P.size.m₁ U₀ α₀ (dirichletRegularSites T ΩD) true := by
    intro j hj c s hc hReg
    obtain ⟨B, M', hRect, hSide, hmj⟩ := retained_base_cover_grid (S := T) c hc
    let w := S.L ^ (P.size.m₁ + j)
    let D := B.fineSites w 0
    let E := B.fineSites w (P.size.R_sf * w)
    have hDE : D ⊆ E := B.fineSites_mono_margin w (Nat.zero_le _)
    have hRegE : ∀ x ∈ E, reduceCover (SequenceAverages.N0 S) x ∈ Z ∩ T.toDomSeq.Ω (j - 1) :=
      retained_base_cover_region (S := T) hj hRge (by
        change 6 * (S.L : ℝ) * R₁ * M₁ ≤ ((T.R * T.L^T.mM : ℕ) : ℝ)
        rw [hProduct]
        exact hRM) ΩD hΩ Z hZ hc hRect hReg
    have hLocal := retained_base_cover_field_bounds (S := T) hG hα hField hj hRegE
    have hM' : (M' : ℝ) * (S.L : ℝ)^j = s := by exact_mod_cast hmj
    have hUpper : (s : ℝ) ≤ 20 * (S.L : ℝ) * M₁ * (S.L : ℝ)^j := by
      have hh := hc.2.2.2.1
      change s ≤ 20 * S.L * S.L^P.size.m₁ * S.L^j at hh
      dsimp only [M₁]
      exact_mod_cast hh
    have hSide' : (M' : ℝ) ≤ 20 * (S.L : ℝ) * M₁ :=
      le_of_mul_le_mul_right (hM'.trans_le hUpper) (pow_pos hLp _)
    have hBudget : (M' : ℝ) * ((S.L : ℝ)^3 * α) ≤ c₅ := by
      refine (mul_le_mul_of_nonneg_right hSide' (by positivity)).trans ?_
      dsimp only [K₁] at hSmall
      nlinarith only [hSmall, mul_nonneg hRnonneg (mul_nonneg (by positivity : 0 ≤ M₁)
        (mul_nonneg (pow_nonneg hLp.le 3) hα))]
    obtain ⟨u, A, hu, hA, hLink, hA_Bounds⟩ := hGauge S.k j hj B M'
      (fun μ => (hSide μ).le) ⟨0, hSide 0⟩
      (fun μ z => U μ (reduceCover (SequenceAverages.N0 S) z)) ((S.L : ℝ)^3 * α)
      (by positivity) hBudget
      (fun μ z hz hz' => hU μ _ (hRegE z hz).1 (by
        simpa only [reduceCover_step] using (hRegE _ hz').1))
      hLocal.1
      (fun μ x hx hx' hSix => hLocal.2 μ x hx hx' (fun ν hν =>
        ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
    let C := fun μ z => (a0 S : ℂ) • A μ z
    have hBound := retained_base_cover_log_bounds (S := S) D j _ A hA_Bounds
    have hLe : B₂ * (M' : ℝ) * ((S.L : ℝ)^3 * α) ≤
        ((s : ℝ) / (S.L : ℝ)^j) * α₀ := by
      rw [show (s : ℝ) / (S.L : ℝ)^j = M' from (div_eq_iff (pow_pos hLp _).ne').2 hM'.symm]
      dsimp only [α₀, Creg]
      have hh := mul_nonneg hRnonneg (mul_nonneg hB₂
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) M') (mul_nonneg (pow_nonneg hLp.le 3) hα)))
      nlinarith only [hh]
    have hD {z : Blocks.Zp} (hz : z ∈ Blocks.Box c s) : z ∈ D := by
      change z ∈ B.fineSites (T.L^(P.size.m₁ + j)) 0
      rw [hRect]
      exact hz
    refine ⟨fun z => (u z)⁻¹, C, fun z hz => G.carrier.inv_mem (hu z (hDE (hD hz))),
      ?_, ?_, ?_⟩
    · intro μ z hz hz'
      obtain ⟨hv, _, _⟩ := hBound μ z (hD hz)
      have hU₀ := hExt μ (Blocks.proj z) (hRegE z (hDE (hD hz))).1 (by
        rw [← Blocks.DomSeq.proj_add_ez]
        exact (hRegE _ (hDE (hD hz'))).1)
      refine ⟨G.smul_mem_lie (hA μ z) (a0 S), ?_, ?_⟩
      · change (u z)⁻¹ * retainedBaseGaugeExtension Z U μ
          (Blocks.proj (N := SequenceAverages.N0 S) z) * ((u (z + Blocks.DomSeq.ez μ))⁻¹)⁻¹ =
          expU (Complex.I • C μ z)
        rw [hU₀, inv_inv]
        exact hLink μ z (hDE (hD hz)) (hDE (hD hz'))
      · exact (le_div_iff₀ (pow_pos hLp j)).2 ((mul_comm _ _).le.trans (hv.trans hLe))
    · intro μ ν z hz _ _ _
      have hd := (hBound ν z (hD hz)).2.1 μ
      have hd' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 2)).2
        ((mul_comm _ _).le.trans (hd.trans hLe))
      rw [← pow_mul, mul_comm j 2] at hd'
      exact hd'
    · intro _ μ z hz
      have hz' : z ∈ Blocks.Box c s := hz z (by simp [Blocks.supZ])
      have hSecond := (hBound μ z (hD hz')).2.2
      have hSecond' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 3)).2
        ((mul_comm _ _).le.trans (hSecond.trans hLe))
      rw [← pow_mul, mul_comm j 3] at hSecond'
      exact hSecond'
  refine ⟨hCells, hSep, hReg₂, hExt, ?_⟩
  intro hWide hTorus hRM' X α₁ hα₁ hX hCut
  have hGeo : RetainedPairSettingGeometry (S := T) G ΩD U₀ P θ ϱ := by
    refine ⟨hWide, hSep, ?_, hTorus, Or.inl ⟨le_rfl, retained_base_grid_dirichlet hm hCells ΩD hGrid⟩⟩
    rw [hProduct]
    refine max_le (le_max_left _ _ |>.trans hRM') (max_le ?_ ?_)
    · have hRreal : (S.L : ℝ) ≤ R₁ := by
        have hl : 21 * (S.L : ℝ) ≤ R₁ := by
          change 21 * (S.L : ℝ) ≤ (P.size.R_sf : ℝ)
          exact_mod_cast hRge
        linarith
      have hMpos : 1 ≤ M₁ := one_le_pow₀ hL
      calc
        4 * (S.L : ℝ)^2 ≤ 6 * (S.L : ℝ) * S.L := by nlinarith
        _ ≤ 6 * (S.L : ℝ) * R₁ := mul_le_mul_of_nonneg_left hRreal (by positivity)
        _ ≤ 6 * (S.L : ℝ) * R₁ * M₁ := le_mul_of_one_le_right (by positivity) hMpos
        _ ≤ _ := hRM
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans hRM')
  have hReg : T.toDomSeq.RegWide G T.mM U₀ α₀ (dirichletRegularSites T ΩD) := by
    intro j hj c s hc hR
    obtain ⟨v, A, hv, hA, hD, _⟩ := hReg₂ j hj c s hc hR
    exact ⟨v, A, hv, hA, hD, fun h => by cases h⟩
  obtain ⟨hLie, hXReg⟩ := retained_base_complex_regular (S := T) ΩD Z hZ U X hX
  have hK₁ : 0 < K₁ := by dsimp only [K₁, M₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂, M₁]; positivity
  have hCut' := (BaseSetting.set_smallness hα hα₁ hK₁ hK₂ hCut).2
  have hBudget : 30 * (N : ℝ) * (T.L : ℝ)^3 * (T.L : ℝ)^T.mM * α₀ + α₁ ≤
      retainedRegularSettingCutoff (S := T) P N cPair cAvg c₆ cS := by
    change 30 * (N : ℝ) * (S.L : ℝ)^3 * M₁ * (Creg * α) + α₁ ≤
      retainedRegularSettingCutoff (S := S) P N cPair cAvg c₆ cS
    rw [show 30 * (N : ℝ) * (S.L : ℝ)^3 * M₁ * (Creg * α) = K₂ * α by
      dsimp only [K₂]; ring]
    exact hCut'
  have hBase := (retained_regular_pair_setting (S := T) hG hGc hconn P
    cPair cAvg c₆ cS θ ϱ hcAvg ΩD U₀ hGeo
    (retained_base_extension_mem Z U hU) α₀ hα₀ hReg X α₁ hα₁ hLie hXReg hBudget).1
  exact ⟨hBase, fun _ _ _ hJ => ⟨hBase, hJ⟩⟩

/-- The base setting with the box-gauge coefficients at the common grid
of the propagator and box estimates. -/
theorem retained_base_pair_setting_at_exponent {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ)
    (hcAvg : 0 < cAvg) (hBox : RetainedBoxGaugeTheorem hG S.L P.size.m₁ P.size.R_sf) :
    ∃ c₅ B₂ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧
      RetainedBaseSettingTheorem (S := S) hG P cPair cAvg c₆ cS θ ϱ c₅ B₂ := by
  have hRge := P.size.R_sf_ge
  have hR₁ : 2 ≤ P.size.R_sf := by have := S.three_le_L; omega
  have hMargin : 2 ≤ P.size.R_sf * S.L^P.size.m₁ :=
    hR₁.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  obtain ⟨c₅, B₂, hc₅, hB₂, hGauge⟩ := hBox S.three_le_L S.L_odd hMargin
  exact ⟨c₅, B₂, hc₅, hB₂,
    retained_base_pair_setting_of_box_bounds hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg hB₂ hGauge⟩

/-- The box coefficients work on any admissible propagator grid above
the box-gauge threshold, which is chosen before the field and domain. -/
theorem retained_base_pair_setting {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mBox : ℕ, ∀ (P : RetainedPropagatorCorollaryParameters S.L),
      mBox ≤ P.size.m₁ →
      ∀ (cPair cAvg c₆ cS θ ϱ : ℝ), 0 < cAvg →
      ∃ c₅ B₂ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧
        RetainedBaseSettingTheorem (S := S) hG P cPair cAvg c₆ cS θ ϱ c₅ B₂ := by
  obtain ⟨mBox, hBox⟩ := retained_landau_box_at_least S G hG hGc hconn
  exact ⟨mBox, fun P hm cPair cAvg c₆ cS θ ϱ hcAvg =>
    retained_base_pair_setting_at_exponent hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg
      (hBox P.size.m₁ P.size.R_sf hm P.size.R_sf_ge)⟩

/-- Increase the wide-class block threshold to the least power which also
meets the box-gauge threshold. The small-field and walk constants are fixed. -/
def retainedBaseCommonParameters {L : ℕ} (hL : 1 < (L : ℝ))
    (P : RetainedPropagatorCorollaryParameters L) (mBox : ℕ) :
    RetainedPropagatorCorollaryParameters L := by
  let Q := P.size
  let B := (L : ℝ) * (L : ℝ)^Q.r₀ * (L : ℝ)^Q.m₀
  let M := max Q.Mstar ((L : ℝ)^mBox)
  let m := max Q.m₁ mBox
  have hLeast : IsLeastPropagatorExponent L (max M B) m := by
    change IsLeast {n : ℕ | max M B ≤ (L : ℝ)^n} m
    constructor
    · have hQ : max Q.Mstar B ≤ (L : ℝ)^m :=
        Q.m₁_least.1.trans (pow_le_pow_right₀ hL.le (le_max_left _ _))
      exact max_le
        (max_le ((le_max_left _ _).trans hQ) (pow_le_pow_right₀ hL.le (le_max_right _ _)))
        ((le_max_right _ _).trans hQ)
    · intro n hn
      change max M B ≤ (L : ℝ)^n at hn
      have hOld : max Q.Mstar B ≤ (L : ℝ)^n :=
        max_le (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
          ((le_max_right _ _).trans hn)
      have hBox : (L : ℝ)^mBox ≤ (L : ℝ)^n :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hn
      exact max_le (Q.m₁_least.2 hOld) ((pow_le_pow_iff_right₀ hL).mp hBox)
  exact { P with
    size := { Q with Mstar := M, m₁ := m, m₁_least := hLeast }
    Mstar_ge := P.Mstar_ge.trans (le_max_left _ _) }

/-- The propagator and box thresholds admit a common block size in the
physical base setting. -/
theorem retained_base_pair_setting_available {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (S : SeqDom) (cPair cAvg c₆ cS θ ϱ : ℝ) (hcAvg : 0 < cAvg) :
    ∃ (P : RetainedPropagatorCorollaryParameters S.L) (c₅ B₂ : ℝ),
      0 < c₅ ∧ 0 ≤ B₂ ∧
      RetainedBaseSettingTheorem (S := S) hG P cPair cAvg c₆ cS θ ϱ c₅ B₂ := by
  obtain ⟨P, _⟩ := retained_propagator_corollary_at_reference S G hGc hG hconn hcAvg
  obtain ⟨mBox, hBase⟩ := retained_base_pair_setting (S := S) hG hGc hconn
  have hL : (1 : ℝ) < S.L := by
    exact_mod_cast (show 1 < S.L from lt_of_lt_of_le (by decide) S.three_le_L)
  let Q := retainedBaseCommonParameters hL P mBox
  exact ⟨Q, hBase Q (le_max_right _ _) cPair cAvg c₆ cS θ ϱ hcAvg⟩

end

end CoreLean.WalkLocal
