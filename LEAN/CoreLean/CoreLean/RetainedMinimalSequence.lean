module

public import CoreLean.RetainedPairGeometry
public import CoreLean.RetainedSupportInner

@[expose] public section

/-!
# The minimal sequences of a domain (`def:minimal-sequence`)

`def:minimal-sequence` of BALABAN_CORE.tex (`caba3218c234`, line 7333), on the actual torus of a sequence
`S : SeqDom` (only its `L`, `k`, `m_𝕋` are used).

* `LayerConditionData`, `LayerCondition`, `IsLayerBlockSize`: `M_c` is the least power of `L` with the conditions
  `eq:layer-condition`, `eq:layer-condition-operators`, `eq:layer-condition-walks`. Their numbers (`M₁`, `R₂` of
  `thm:minimiser`, the rates `δ₀`, `δ₁`, `δ₂`, the numbers of `prop:pair-operators`, `prop:landau-variants`,
  `thm:critical`, `lem:plaquette-fields`, and `M_w`, `R_W`, `δ_w`, `δ₅`) enter as parameters. By the manuscript
  they depend on `L`, `G` and `β_d` only. The maximum over `0 ≤ k ≤ 32` of the third walk condition is stated
  as the conjunction over these `k`.
* `minimalDomain`: `Ω_1(X)` is the union of the cubes of `π^{M_c}_1` which lie in `X` at an `ℓ^∞`-distance of
  at least `M₁a₀` from `Xᶜ`. `Ω_{n+1}(X)` is the union of the cubes of `π^{M_c}_{n+1}` which lie in `Ω_n(X)` at a
  distance greater than `27M_ca_n` from its complement. The distance of a cube from a set is the infimum
  `setDist`; the condition is void when the complement is empty, where the distance is `+∞`.
* `minimalSeq`: the minimal sequence of order `n` (`eq:minimal-sequence`) as a `SeqDom` with the block size `M_c`
  (`minimalSeq_mM`) and the separation `27` (`minimalSeq_R`). The separation `eq:separation` is proved
  (`lt_setDist_cubesOf`). `minimalDetSet` is the determining set `𝐁_n(X)`.
* `minimal_support_collar`: `X` contains every point within `R₂M₁a₁` of `Ω₁(X)`, given `M_c ≥ LR₂M₁`, the first
  condition of `eq:layer-condition`. This is the collar `RetainedSupportWideCollar` of the supports of §9.
  `minimal_support_cubeUnion`: `X` is a union of cubes of `π^{M₁}_0`. Together these say that `X` is a support of
  the minimal sequences (the remark after the definition, `def:support`). The proof is the manuscript's: a grid
  cube at a positive distance from `Xᶜ` has all the cubes touching it in `X` (`dist_ge_of_far`).
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

/-! ### The conditions on `M_c` -/

/-- The numbers entering the conditions on `M_c`. They are parameters, each depending on `L`, `G` and `β_d` only:
`M₁`, `R₂` of `thm:minimiser`, the rates `δ₀`, `δ₁`, `δ₂` of `thm:propagators`, `thm:landau-operators`,
`thm:background-field`, `C_pf`, `c'₅`, `a₅`, `ϱ_b`, `θ_b`, `R₁` of `prop:pair-operators`,
`prop:landau-variants`, `thm:critical`, `lem:plaquette-fields`, and `M_w`, `R_W`, `δ_w` of
`def:parameter-operators`(i) and `δ₅` of `prop:parameter-field`. -/
structure LayerConditionData where
  M₁ : ℝ
  R₂ : ℝ
  R₁ : ℝ
  δ₀ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  Cpf : ℝ
  c₅' : ℝ
  a₅ : ℝ
  ϱb : ℝ
  θb : ℝ
  Mw : ℝ
  RW : ℝ
  δw : ℝ
  δ₅ : ℝ

namespace LayerConditionData

variable (D : LayerConditionData)

/-- `δ_⋆ = (1/4) min{δ₀, δ₁, δ₂}`. -/
def δStar : ℝ := (1 / 4) * min D.δ₀ (min D.δ₁ D.δ₂)

/-- The conditions `eq:layer-condition`, `eq:layer-condition-operators`, `eq:layer-condition-walks` on `M_c`. -/
def Condition (L : ℕ) (Mc : ℝ) : Prop :=
  -- eq:layer-condition
  L * D.R₂ * D.M₁ ≤ Mc ∧ 8 * Real.log L ≤ 27 * D.δStar * Mc ∧
  blockR1 L (1 / 2) ((1 / 8) * D.δStar) ≤ 27 * Mc ∧
  -- eq:layer-condition-operators
  (D.M₁ + 1) * D.Cpf ≤ Mc + 1 ∧ D.a₅ * (20 * L + 3 * D.R₁) * D.M₁ * (L : ℝ) ^ 3 ≤ D.c₅' * (Mc + 1) ∧
  max D.ϱb (blockR1 L (1 / 2) ((1 / 2) * D.θb)) ≤ 27 * Mc ∧ 6 * D.R₁ * D.M₁ ≤ Mc ∧
  -- eq:layer-condition-walks
  max ((20 + 2 * D.RW) * L) D.R₁ * D.Mw ≤ Mc ∧ 16 * Real.log L ≤ 27 * D.δw * Mc ∧
  blockR1 L (1 / 2) ((1 / 8) * D.δ₅) ≤ 27 * Mc ∧
  ∀ k ≤ 32, blockR1 L (1 / 4) ((2⁻¹ : ℝ) ^ k * ((1 / 4) * D.δ₀)) ≤ 27 * Mc ∧
    blockR1 L (1 / 2) ((2⁻¹ : ℝ) ^ (k + 1) * ((1 / 4) * D.δ₀)) ≤ 27 * Mc

variable {D} {L : ℕ} {Mc : ℝ}

/-- `L R₂ M₁ ≤ M_c`, the first condition of `eq:layer-condition`. -/
theorem Condition.L_mul_R₂_mul_M₁_le (h : D.Condition L Mc) : L * D.R₂ * D.M₁ ≤ Mc := h.1

/-- `ϱ_b ≤ 27 M_c`, from the third condition of `eq:layer-condition-operators`. -/
theorem Condition.ϱb_le (h : D.Condition L Mc) : D.ϱb ≤ 27 * Mc :=
  (le_max_left _ _).trans h.2.2.2.2.2.1

variable (D)

/-- **`M_c = L^{m_c}`** is the smallest power of `L` with the conditions of `def:minimal-sequence`. -/
def IsLayerBlockSize (L mc : ℕ) : Prop :=
  D.Condition L ((L : ℝ) ^ mc) ∧ ∀ m < mc, ¬ D.Condition L ((L : ℝ) ^ m)

end LayerConditionData

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

/-! ### The domains `Ω_n(X)` -/

/-- `Ω₁(X)`: the cubes of `π^{M_c}_1` in `X` at an `ℓ^∞`-distance of at least `M₁a₀` from `Xᶜ`. -/
def minimalFirst (m₁ mc : ℕ) (X : Set Torus) : Set Torus :=
  cubesOf S (gridSide S (S.L ^ mc) 1)
    {c | c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) 1) ∧ cell (gridSide S (S.L ^ mc) 1) c ⊆ X ∧
      (Xᶜ.Nonempty → (S.L : ℝ) ^ m₁ * a0 S ≤ setDist Xᶜ (cell (gridSide S (S.L ^ mc) 1) c))}

/-- `Ω_{n+1}(X)` from `Ω = Ω_n(X)`: the cubes of `π^{M_c}_{n+1}` in `Ω` at an `ℓ^∞`-distance greater than
`27M_ca_n` from `Ωᶜ`. -/
def minimalNext (mc n : ℕ) (Ω : Set Torus) : Set Torus :=
  cubesOf S (gridSide S (S.L ^ mc) (n + 1))
    {c | c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) (n + 1)) ∧
      cell (gridSide S (S.L ^ mc) (n + 1)) c ⊆ Ω ∧
      (Ωᶜ.Nonempty → 27 * gridSide S (S.L ^ mc) n < setDist Ωᶜ (cell (gridSide S (S.L ^ mc) (n + 1)) c))}

/-- The recursion `Ω_0 = 𝕋`, `Ω_1 = first`, `Ω_{n+2} = next (n + 1) Ω_{n+1}`, apart from the sequence: the domains of
`def:minimal-sequence` read the sequence only through `minimalFirst` and `minimalNext`, that is through `L`, `k`, and
`m_𝕋`, and with the recursion kept apart this holds definitionally. -/
def minimalDomainRec {β : Type*} (first : Set β) (next : ℕ → Set β → Set β) : ℕ → Set β
  | 0 => univ
  | 1 => first
  | n + 2 => next (n + 1) (minimalDomainRec first next (n + 1))

@[simp] lemma minimalDomainRec_zero {β : Type*} (first : Set β) (next : ℕ → Set β → Set β) :
    minimalDomainRec first next 0 = univ := rfl

/-- The domains `Ω_0 = 𝕋 ⊃ Ω_1(X) ⊃ Ω_2(X) ⊃ …` of `def:minimal-sequence`. -/
def minimalDomain (m₁ mc : ℕ) (X : Set Torus) (i : ℕ) : Set Torus :=
  minimalDomainRec (minimalFirst S m₁ mc X) (minimalNext S mc) i

theorem minimalDomain_succ_subset (m₁ mc : ℕ) (X : Set Torus) (n : ℕ) :
    minimalDomain S m₁ mc X (n + 1) ⊆ minimalDomain S m₁ mc X n := by
  cases n with
  | zero => exact subset_univ _
  | succ n =>
    change minimalNext S mc (n + 1) (minimalDomain S m₁ mc X (n + 1)) ⊆ _
    exact iUnion₂_subset fun c hc => hc.2.1

theorem minimalDomain_one_subset (m₁ mc : ℕ) (X : Set Torus) : minimalDomain S m₁ mc X 1 ⊆ X :=
  iUnion₂_subset fun c hc => hc.2.1

/-- `Ω_n(X)`, `n ≥ 1`, is a union of cubes of `π^{M_c}_n`. -/
theorem minimalDomain_cubes (m₁ mc : ℕ) (X : Set Torus) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C ⊆ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) n),
      minimalDomain S m₁ mc X n = cubesOf S (gridSide S (S.L ^ mc) n) C := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  cases i with
  | zero => exact ⟨{c | c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) 1) ∧ cell (gridSide S (S.L ^ mc) 1) c ⊆ X ∧
      (Xᶜ.Nonempty → (S.L : ℝ) ^ m₁ * a0 S ≤ setDist Xᶜ (cell (gridSide S (S.L ^ mc) 1) c))}, fun c hc => hc.1, rfl⟩
  | succ i => exact ⟨{c | c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) (i + 1 + 1)) ∧
      cell (gridSide S (S.L ^ mc) (i + 1 + 1)) c ⊆ minimalDomain S m₁ mc X (i + 1) ∧
      ((minimalDomain S m₁ mc X (i + 1))ᶜ.Nonempty → 27 * gridSide S (S.L ^ mc) (i + 1) <
        setDist (minimalDomain S m₁ mc X (i + 1))ᶜ (cell (gridSide S (S.L ^ mc) (i + 1 + 1)) c))},
      fun c hc => hc.1, rfl⟩

/-- The lattices of the grids `π^{M'}_j` lie in `T^{(0)}`. -/
theorem lat_gridSide_subset (M' j : ℕ) (hM' : ∃ m, M' = S.L ^ m) :
    Lat (ellT S.L S.mT) (gridSide S M' j) ⊆ S.TL 0 := by
  obtain ⟨m, rfl⟩ := hM'
  refine lat_subset (q := S.L ^ (m + j)) ?_
  unfold gridSide sp
  push_cast
  ring

/-- **The separation of a union of cubes from a set**: if each of finitely many cubes is at a distance greater
than `d` from `A`, so is their union. -/
theorem lt_setDist_cubesOf {A C : Set Torus} {s d : ℝ} (hC : C.Finite) (hA : A.Nonempty)
    (hB : (cubesOf S s C).Nonempty) (h : ∀ c ∈ C, d < setDist A (cell s c)) :
    d < setDist A (cubesOf S s C) := by
  obtain ⟨y₀, hy₀⟩ := hB
  obtain ⟨c₀, hc₀, -⟩ := mem_iUnion₂.1 hy₀
  have hF : hC.toFinset.Nonempty := ⟨c₀, hC.mem_toFinset.2 hc₀⟩
  have hdm : d < hC.toFinset.inf' hF (fun c => setDist A (cell s c)) :=
    (Finset.lt_inf'_iff hF).2 fun c hc => h c (hC.mem_toFinset.1 hc)
  refine hdm.trans_le (le_csInf ?_ ?_)
  · obtain ⟨x, hx⟩ := hA
    exact ⟨_, x, hx, y₀, hy₀, rfl⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
    exact (Finset.inf'_le _ (hC.mem_toFinset.2 hc)).trans (setDist_le hx hyc)

/-! ### The minimal sequence of order `n` -/

/-- **The minimal sequence of `X` of the order `n`** (`eq:minimal-sequence`):
`𝕋 ⊃ Ω₁(X) ⊃ … ⊃ Ω_n(X) ⊃ ∅ ⊃ …`, with the block size `M_c = L^{m_c}` and the separation `27`. -/
def minimalSeq (m₁ mc : ℕ) (X : Set Torus) (n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := mc
  mM_le := hmc
  R := 27
  one_le_R := by norm_num
  Ω := fun i => if i ≤ n then minimalDomain S m₁ mc X i else ∅
  Ω_zero := by simp [minimalDomain]
  Ω_succ := by
    intro i
    by_cases h : i + 1 ≤ n
    · simp only [h, (by omega : i ≤ n), if_true]
      exact minimalDomain_succ_subset S m₁ mc X i
    · simp only [h, if_false]
      exact empty_subset _
  Ω_top := by
    intro i hi
    show (if i ≤ n then minimalDomain S m₁ mc X i else ∅) = ∅
    exact if_neg (by omega)
  cubes := by
    intro i hi1 _
    by_cases h : i ≤ n
    · simp only [h, if_true]
      exact minimalDomain_cubes S m₁ mc X hi1
    · simp only [h, if_false]
      exact ⟨∅, empty_subset _, by simp⟩
  sep := by
    intro i hi1 hik hcomp hne
    have hi : i + 1 ≤ n := by
      by_contra h
      simp only [h, if_false] at hne
      exact hne.ne_empty rfl
    simp only [hi, (by omega : i ≤ n), if_true] at hcomp hne ⊢
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change ((27 * S.L ^ mc : ℕ) : ℝ) * sp S.L S.k (i' + 1) <
      setDist (minimalDomain S m₁ mc X (i' + 1))ᶜ (minimalNext S mc (i' + 1) (minimalDomain S m₁ mc X (i' + 1)))
    have e : ((27 * S.L ^ mc : ℕ) : ℝ) * sp S.L S.k (i' + 1) = 27 * gridSide S (S.L ^ mc) (i' + 1) := by
      unfold gridSide; push_cast; ring
    rw [e]
    refine lt_setDist_cubesOf S ?_ hcomp hne fun c hc => hc.2.2 hcomp
    exact ((S.finite_TL (Nat.zero_le _)).subset (lat_gridSide_subset S _ _ ⟨mc, rfl⟩)).subset
      fun c hc => hc.1

variable {S}

theorem minimalSeq_mM {m₁ mc : ℕ} {X : Set Torus} {n : ℕ} (hn : n ≤ S.k) (hmc : mc ≤ S.mT) :
    (minimalSeq S m₁ mc X n hn hmc).mM = mc := rfl

theorem minimalSeq_R {m₁ mc : ℕ} {X : Set Torus} {n : ℕ} (hn : n ≤ S.k) (hmc : mc ≤ S.mT) :
    (minimalSeq S m₁ mc X n hn hmc).R = 27 := rfl

theorem minimalSeq_Ω {m₁ mc : ℕ} {X : Set Torus} {n : ℕ} (hn : n ≤ S.k) (hmc : mc ≤ S.mT) {i : ℕ}
    (hi : i ≤ n) : (minimalSeq S m₁ mc X n hn hmc).Ω i = minimalDomain S m₁ mc X i := by
  simp [minimalSeq, hi]

theorem minimalSeq_Ω_of_lt {m₁ mc : ℕ} {X : Set Torus} {n : ℕ} (hn : n ≤ S.k) (hmc : mc ≤ S.mT) {i : ℕ}
    (hi : n < i) : (minimalSeq S m₁ mc X n hn hmc).Ω i = ∅ := by
  show (if i ≤ n then minimalDomain S m₁ mc X i else ∅) = ∅
  exact if_neg (by omega)

variable (S)

/-- **The determining set `𝐁_n(X)`** of the minimal sequence of `X` of the order `n`. -/
def minimalDetSet (m₁ mc : ℕ) (X : Set Torus) (n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) :
    Set (ℕ × Torus) :=
  (minimalSeq S m₁ mc X n hn hmc).detSet

/-! ### `X` is a support of its minimal sequences -/

/-- The torus is a whole number of cubes of the grid `π^{L^m}_j` when `m + j ≤ m_𝕋 + k`. -/
theorem ellT_eq_gridSide {m j : ℕ} (h : m + j ≤ S.mT + S.k) :
    ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (m + j)) : ℕ) : ℝ) * gridSide S (S.L ^ m) j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have e : (S.L : ℝ) ^ (S.mT + S.k - (m + j)) * (S.L : ℝ) ^ m * (S.L : ℝ) ^ j = (S.L : ℝ) ^ (S.mT + S.k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold ellT gridSide sp eta
  push_cast
  rw [pow_add] at e
  field_simp
  linear_combination (-1 : ℝ) * e

theorem gridSide_pos (m j : ℕ) : 0 < gridSide S (S.L ^ m) j := by
  unfold gridSide
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  have : (0 : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos m
  positivity

/-- A union of cubes of a grid is a union of cubes of every refinement by an odd factor. -/
theorem isCubeUnion_refine {s s' : ℝ} {M H : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    (hss' : s' = (2 * H + 1 : ℕ) * s) {X : Set Torus} (hX : IsCubeUnion S s' X) : IsCubeUnion S s X := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨{x | x ∈ Lat (ellT S.L S.mT) s ∧ ∃ c ∈ C, x ∈ cell s' c}, fun x hx => hx.1, ?_⟩
  ext z
  simp only [cubesOf, mem_iUnion, exists_prop, mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hz⟩
    have hz' := hz
    rw [cell_eq_biUnion hs hM hp hss' (hC hc)] at hz'
    simp only [mem_iUnion, exists_prop, mem_inter_iff] at hz'
    obtain ⟨x, ⟨hx, hxc⟩, hzx⟩ := hz'
    exact ⟨x, ⟨hx, c, hc, hxc⟩, hzx⟩
  · rintro ⟨x, ⟨hx, c, hc, hxc⟩, hzx⟩
    refine ⟨c, hc, ?_⟩
    rw [cell_eq_biUnion hs hM hp hss' (hC hc)]
    simp only [mem_iUnion, exists_prop, mem_inter_iff]
    exact ⟨x, ⟨hx, hxc⟩, hzx⟩

/-- **A grid cube at a positive distance from the complement of a union of grid cubes has every cube touching it
in the union**: every point outside the union is at a distance of at least the side from the cube. -/
theorem dist_ge_of_far {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {X : Set Torus} (hX : IsCubeUnion S s X) {c₀ : Torus} (hc₀ : c₀ ∈ Lat (ellT S.L S.mT) s) {r : ℝ}
    (hr : 0 < r) (hfar : Xᶜ.Nonempty → r ≤ setDist Xᶜ (cell s c₀)) {y z : Torus} (hy : y ∉ X)
    (hz : z ∈ cell s c₀) : s ≤ dist y z := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨C, hC, rfl⟩ := hX
  obtain ⟨c', hc', hyc'⟩ := cells_cover (p := ellT S.L S.mT) hs y
  have hc'C : c' ∉ C := fun h => hy (mem_iUnion₂.2 ⟨c', h, hyc'⟩)
  have hy' : ‖y - c'‖ ≤ s / 2 := mem_cell.1 hyc'
  have hz' : ‖z - c₀‖ ≤ s / 2 := mem_cell.1 hz
  have hnorm : ‖c' - c₀‖ < 2 * s := by
    calc ‖c' - c₀‖ = ‖-(y - c') + (y - z) + (z - c₀)‖ := by congr 1; abel
      _ ≤ ‖-(y - c')‖ + ‖y - z‖ + ‖z - c₀‖ := norm_add₃_le
      _ < s / 2 + s + s / 2 := by
          have hyz : ‖y - z‖ < s := by rw [← dist_eq_norm]; exact hlt
          rw [norm_neg]
          linarith
      _ = 2 * s := by ring
  have hv : ∀ ν, ∃ v : ℝ, ((v : ℝ) : AddCircle (ellT S.L S.mT)) = (c' - c₀) ν ∧ |v| ≤ s := by
    intro ν
    obtain ⟨r', hr'⟩ := (lat_sub hc' hc₀) ν
    obtain ⟨m, hm, hmn, -⟩ := latC_norm hs hM hp r'
    refine ⟨m * s, by rw [hr', hm], ?_⟩
    have h2 : |(m : ℝ)| * s < 2 * s := by
      rw [← hmn, ← hr']
      exact (coord_le _ ν).trans_lt hnorm
    have h3 : |(m : ℝ)| < 2 := lt_of_mul_lt_mul_right h2 hs.le
    have h4 : |m| ≤ 1 := by
      have : ((|m| : ℤ) : ℝ) < 2 := by push_cast; exact h3
      have : |m| < 2 := by exact_mod_cast this
      omega
    have h5 : |(m : ℝ)| ≤ 1 := by
      have : ((|m| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h4
      push_cast at this
      exact this
    rw [abs_mul, abs_of_pos hs]
    nlinarith
  choose v hv hvs using hv
  let q : ℝ → Torus := fun t => c₀ + fun ν => (((1 / 2 + t) * v ν : ℝ) : AddCircle (ellT S.L S.mT))
  let w : Torus := c₀ + fun ν => (((1 / 2) * v ν : ℝ) : AddCircle (ellT S.L S.mT))
  have hw : w ∈ cell s c₀ := by
    rw [mem_cell]
    simp only [w, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_mul]
    have := hvs ν
    norm_num
    linarith
  have hqc (t : ℝ) (ht0 : 0 < t) (ht : t < 1 / 2) : ‖q t - c'‖ < s / 2 := by
    have e : q t - c' = fun ν => (((t - 1 / 2) * v ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
      funext ν
      have h1 : (q t - c') ν = (((1 / 2 + t) * v ν : ℝ) : AddCircle (ellT S.L S.mT)) - (c' - c₀) ν := by
        simp only [q, Pi.sub_apply, Pi.add_apply]
        abel
      rw [h1, ← hv ν, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e, pi_norm_lt_iff (by positivity)]
    intro ν
    refine (norm_coe_le _).trans_lt ?_
    rw [abs_mul, abs_of_neg (by linarith : t - 1 / 2 < 0)]
    have := hvs ν
    have := abs_nonneg (v ν)
    nlinarith
  have hqX (t : ℝ) (ht0 : 0 < t) (ht : t < 1 / 2) : q t ∉ ⋃ c ∈ C, cell s c := by
    intro hmem
    obtain ⟨c, hc, hqc'⟩ := mem_iUnion₂.1 hmem
    have hne : c ≠ c' := fun h => hc'C (h ▸ hc)
    have h1 := cells_inter hs hM hp (hC hc) hc' hne hqc' (mem_cell.2 (hqc t ht0 ht).le)
    linarith [h1.2, hqc t ht0 ht]
  have hqw (t : ℝ) (ht0 : 0 ≤ t) : dist (q t) w ≤ t * s := by
    rw [dist_eq_norm]
    have e : q t - w = fun ν => ((t * v ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
      funext ν
      simp only [q, w, Pi.sub_apply, Pi.add_apply, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (hvs ν) ht0
  set t := min (1 / 4 : ℝ) (r / (2 * s)) with ht_def
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht : t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hts : t * s < r := by
    have h1 : t ≤ r / (2 * s) := min_le_right _ _
    have h2 : t * s ≤ r / (2 * s) * s := mul_le_mul_of_nonneg_right h1 hs.le
    have h3 : r / (2 * s) * s = r / 2 := by field_simp
    linarith
  have hcomp : (⋃ c ∈ C, cell s c)ᶜ.Nonempty := ⟨y, hy⟩
  have h := (hfar hcomp).trans (setDist_le (hqX t ht0 ht) hw)
  linarith [hqw t ht0.le]

/-- A union of cubes of `π^{M_c}_j` is a union of cubes of `π^{M_c}_1`. -/
theorem isCubeUnion_first {mc j : ℕ} (hj : 1 ≤ j) (hjk : mc + j ≤ S.mT + S.k) {X : Set Torus}
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) j) X) : IsCubeUnion S (gridSide S (S.L ^ mc) 1) X := by
  obtain ⟨H, hH⟩ := (S.L_odd.pow : Odd (S.L ^ (j - 1)))
  refine isCubeUnion_refine S (gridSide_pos S mc 1)
    (Nat.mul_pos (by norm_num) (pow_pos S.Lpos _) : 0 < 2 * S.L ^ (S.mT + S.k - (mc + 1)))
    (ellT_eq_gridSide S (by omega)) (H := H) ?_ hX
  have e : (2 * H + 1 : ℕ) = S.L ^ (j - 1) := by omega
  rw [e]
  unfold gridSide sp
  push_cast
  rw [show j = (j - 1) + 1 by omega, pow_add]
  simp only [Nat.add_sub_cancel]
  ring

/-- **The collar of a support**: every point outside `X` is at a distance of at least `M_ca₁` from `Ω₁(X)`. -/
theorem minimalFirst_dist {m₁ mc j : ℕ} (hj : 1 ≤ j) (hjk : mc + j ≤ S.mT + S.k) {X : Set Torus}
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) j) X) {x y : Torus} (hx : x ∉ X)
    (hy : y ∈ minimalFirst S m₁ mc X) : gridSide S (S.L ^ mc) 1 ≤ dist x y := by
  obtain ⟨c₀, ⟨hc₀, -, hfar⟩, hyc₀⟩ := mem_iUnion₂.1 hy
  have hr : 0 < (S.L : ℝ) ^ m₁ * a0 S := by
    have := a0_pos S
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    positivity
  exact dist_ge_of_far S (gridSide_pos S mc 1)
    (Nat.mul_pos (by norm_num) (pow_pos S.Lpos _) : 0 < 2 * S.L ^ (S.mT + S.k - (mc + 1)))
    (ellT_eq_gridSide S (by omega)) (isCubeUnion_first S hj hjk hX) hc₀ hr hfar hx hyc₀

/-- **`X` is a support of its minimal sequences** (the remark after `def:minimal-sequence`): if `M_c ≥ LR₂M₁`, every
point within `R₂M₁a₁` of `Ω₁(X)` lies in `X`. This is the collar of the supports of §9. -/
theorem minimal_support_collar {m₁ mc j n : ℕ} (hj : 1 ≤ j) (hjk : mc + j ≤ S.mT + S.k) (hn : n ≤ S.k)
    (hmc : mc ≤ S.mT) {X : Set Torus} (hX : IsCubeUnion S (gridSide S (S.L ^ mc) j) X) {R₂ : ℕ}
    (hMc : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ mc) :
    RetainedSupportWideCollar (minimalSeq S m₁ mc X n hn hmc) m₁ R₂ X := by
  intro x hx y hy
  have hn1 : 1 ≤ n := by
    by_contra h
    rw [minimalSeq_Ω_of_lt hn hmc (by omega)] at hy
    exact hy
  rw [minimalSeq_Ω hn hmc hn1] at hy
  have hd := minimalFirst_dist S hj hjk hX hx hy
  change (R₂ : ℝ) * (S.L : ℝ) ^ m₁ * sp S.L S.k 1 < dist x y
  refine lt_of_lt_of_le ?_ hd
  unfold gridSide
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos 1
  have hlt : R₂ * S.L ^ m₁ < S.L ^ mc := by
    rcases Nat.eq_zero_or_pos (R₂ * S.L ^ m₁) with h0 | hpos
    · rw [h0]; exact pow_pos S.Lpos _
    · have h3 := S.three_le_L
      calc R₂ * S.L ^ m₁ < S.L * (R₂ * S.L ^ m₁) := by nlinarith
        _ = S.L * R₂ * S.L ^ m₁ := by ring
        _ ≤ S.L ^ mc := hMc
  have hlt' : (R₂ : ℝ) * (S.L : ℝ) ^ m₁ < ((S.L ^ mc : ℕ) : ℝ) := by exact_mod_cast hlt
  exact mul_lt_mul_of_pos_right hlt' hsp

/-- `X` is a union of cubes of `π^{M₁}_0` (the first condition of `def:support`), for `M₁ ≤ M_c`. -/
theorem minimal_support_cubeUnion {m₁ mc j : ℕ} (hm : m₁ ≤ mc) (hjk : mc + j ≤ S.mT + S.k) {X : Set Torus}
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) j) X) : IsCubeUnion S (gridSide S (S.L ^ m₁) 0) X := by
  obtain ⟨H, hH⟩ := (S.L_odd.pow : Odd (S.L ^ (mc - m₁ + j)))
  refine isCubeUnion_refine S (gridSide_pos S m₁ 0)
    (Nat.mul_pos (by norm_num) (pow_pos S.Lpos _) : 0 < 2 * S.L ^ (S.mT + S.k - (m₁ + 0)))
    (ellT_eq_gridSide S (by omega)) (H := H) ?_ hX
  have e : (2 * H + 1 : ℕ) = S.L ^ (mc - m₁ + j) := by omega
  rw [e]
  unfold gridSide sp
  push_cast
  rw [show mc = m₁ + (mc - m₁) by omega, pow_add]
  simp only [Nat.add_sub_cancel_left, pow_zero, one_mul, pow_add]
  ring

end RetainedSmallField
end CoreLean
