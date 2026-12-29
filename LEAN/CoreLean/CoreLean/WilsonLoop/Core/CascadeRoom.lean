module

public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.StageCascade

/-!
# The room between the thresholds of the cascade — the numbers of `prop:preparatory-tests`

The functions `χ^{(m)}_X` of the cascade (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:cascade`) test the plaquettes of `U^{(m)}_{n,X}` against the thresholds `T_m(p)`.  The stage
`m` removes `χ^{(m)}_X` where `χ^{(m+1)}_X` does not vanish, and this costs a part of the
threshold: `T_{m+1}(p)` is less than `T_m(p)`, by a number which decays by the factor `1/2` with the
distance of the layer from the scale `j = h + m` of the stage (the proof of
`prop:preparatory-tests`, "The numbers of the cascade", `eq:preparatory-room`).

## Main statements

* `Label.IsSmallOld.cascadeMarks_nonempty_iff`: the sites with a number `N_m` are those of
  `(X \ Ω_{j+1}) \ W_h^{∼1}`.
* `Label.IsSmallOld.cascadeMarks_of_mem_reducedRegion`, `.cascadeMarks_of_le_baseOrder`,
  `.cascadeMarks_of_baseOrder_lt`: the number of such a site, which is one only.
* `Label.IsSmallOld.exists_cascadeThreshold_succ_add_le`: **the room of a plaquette**,
  `T_{m+1}(p) + ¼β 2^{-(j-l)} ε_l (a₀/a_l)² ≤ T_m(p)` with the layer `l` of a corner of `p`.
* `Label.IsSmallOld.plaqDev_le_of_cascadeFunction_ne_zero`: where `χ^{(m)}_X ≠ 0` the plaquettes are
  at most `(1 + κ_c)^{N-m+1} T_m(p)` (`eq:preparatory-cascade`).
* `Label.IsSmallOld.cascadeFunction_eq_one`: `χ^{(m)}_X = 1` where they are at most
  `(1 + κ_c)^{N-m} T_m(p)`.
* `Label.IsSmallOld.cascadeFunction_eq_one_of_succ_ne_zero`: **one step of the cascade**.  If
  `χ^{(m+1)}_X ≠ 0` and the plaquettes of `U^{(m)}_{n,X}` exceed those of `U^{(m+1)}_{n,X}` by at
  most the room, then `χ^{(m)}_X = 1`.

## Implementation notes

* **The thresholds** `ε_i` are those of any numbers.  The one condition on them is
  `ε_{j+1} ≤ 2 ε_j`, where the Core has the factor `√2` (`lem:cascade-factor`); this is enough for
  `L ≥ 28`.
* **The layer.**  The Core shows that the threshold `T_{m+1}(p)` is attained at a corner in the
  lowest layer `i` of the corners.  Here `l` is the layer of a corner at which it is attained, which
  is `i` or `i + 1`; the difference is a factor `L²` in the constant `K_pr`.
* **No strict inequality.**  The Core has `<` in `eq:preparatory-cascade`; `≤` needs no positivity
  of the thresholds, and it is what is used.

## References

* Core, `def:cascade`, `eq:cascade`, `prop:preparatory-tests`, `eq:preparatory-cascade`,
  `eq:preparatory-room`, `lem:reduced-regions`, `def:successive-sequences`.
-/

@[expose] public section

open Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The numbers -/

namespace CubeSystem

variable {C : CubeSystem} {ε : ℕ → ℝ≥0∞} {a b c : ℝ} {i : ℕ}

theorem cascadeNumber_le_cascadeNumber (h : a ≤ b) :
    C.cascadeNumber ε a i ≤ C.cascadeNumber ε b i := by
  unfold cascadeNumber
  gcongr

theorem cascadeNumber_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ c) :
    C.cascadeNumber ε a i + C.cascadeNumber ε b i ≤ C.cascadeNumber ε c i := by
  refine le_trans (le_of_eq ?_) (cascadeNumber_le_cascadeNumber h)
  simp only [cascadeNumber, ENNReal.ofReal_add ha hb, add_mul]

/-- A number at the scale `i + 1` against the scale `i`, for `ε_{i+1} ≤ 2 ε_i`:
`c ε_{i+1} (a₀/a_{i+1})² ≤ 2 c L^{-2} ε_i (a₀/a_i)²`. -/
theorem cascadeNumber_succ_le (hc : 0 ≤ c) (hε : ε (i + 1) ≤ 2 * ε i) :
    C.cascadeNumber ε c (i + 1) ≤ C.cascadeNumber ε (2 * c / (C.L : ℝ) ^ 2) i := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hs : (C.spacing 0 / C.spacing (i + 1)) ^ 2 =
      ((C.L : ℝ) ^ 2)⁻¹ * (C.spacing 0 / C.spacing i) ^ 2 := by
    have := (C.spacing_pos i).ne'
    rw [C.spacing_succ]
    field_simp
  calc C.cascadeNumber ε c (i + 1)
      ≤ ENNReal.ofReal c * (2 * ε i) *
          ENNReal.ofReal (((C.L : ℝ) ^ 2)⁻¹ * (C.spacing 0 / C.spacing i) ^ 2) := by
        rw [cascadeNumber, hs]
        gcongr
    _ = C.cascadeNumber ε (2 * c / (C.L : ℝ) ^ 2) i := by
        rw [cascadeNumber, ENNReal.ofReal_mul (by positivity),
          show 2 * c / (C.L : ℝ) ^ 2 = 2 * c * ((C.L : ℝ) ^ 2)⁻¹ from div_eq_mul_inv _ _,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

end CubeSystem

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {ε : ℕ → ℝ≥0∞} {m : ℕ} {x : Site C.size}

theorem cascadeInner_of_oldOrder_lt {i : ℕ} (hi : P.oldOrder n < i) :
    ℓ.cascadeInner P X i = ℓ.reducedRegion P.toOperationParams X i :=
  ite_eq_right hi.ne'

theorem cascadeInner_oldOrder : ℓ.cascadeInner P X (P.oldOrder n) = ℓ.oldNbhd X (P.oldOrder n) 1 :=
  ite_eq_left rfl

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-! ### The regions of the cascade -/

/-- The sets below the regions of the cascade increase. -/
theorem cascadeInner_mono {i i' : ℕ} (hi : P.oldOrder n ≤ i) (hii' : i ≤ i') :
    ℓ.cascadeInner P X i ⊆ ℓ.cascadeInner P X i' := by
  rcases hi.eq_or_lt with rfl | hi
  · rcases hii'.eq_or_lt with rfl | hi'
    · exact subset_rfl
    · rw [cascadeInner_oldOrder, cascadeInner_of_oldOrder_lt hi']
      exact (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl
        hX.isActive.oldOrder_lt_baseOrder.le).trans (hX.reducedRegion_mono (Nat.le_succ _) hi')
  · rw [cascadeInner_of_oldOrder_lt hi, cascadeInner_of_oldOrder_lt (hi.trans_le hii')]
    exact hX.reducedRegion_mono hi.le hii'

/-- **The number of a site of `Z''_{i+1} \ Z''_i`**, `h ≤ i < j` (Core, `def:cascade`(i)). -/
theorem cascadeMarks_of_mem_reducedRegion {i : ℕ} (hi : P.oldOrder n ≤ i)
    (hij : i < P.oldOrder n + m) (hx : x ∈ ℓ.reducedRegion P.toOperationParams X (i + 1))
    (hx' : x ∉ ℓ.cascadeInner P X i) :
    ℓ.cascadeMarks P X ε m x = {(i, C.cascadeNumber ε
      ((1 - P.β * (1 - 2⁻¹ ^ (P.oldOrder n + m - i + 1))) * 2 ^ (2 * (i - P.baseOrder C n - 1)))
        i)} := by
  classical
  rw [← cascadeInner_of_oldOrder_lt (Nat.lt_succ_of_le hi)] at hx
  have hj : x ∈ ℓ.cascadeInner P X (P.oldOrder n + m) := hX.cascadeInner_mono (by omega) hij hx
  have hf : ((Ico (P.oldOrder n) (P.oldOrder n + m)).filter fun i' ↦
      x ∈ ℓ.reducedRegion P.toOperationParams X (i' + 1) \ ℓ.cascadeInner P X i') = {i} := by
    ext i'
    rw [mem_filter, mem_Ico, mem_singleton, mem_sdiff]
    refine ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ?_, ?_⟩
    · rw [← cascadeInner_of_oldOrder_lt (Nat.lt_succ_of_le h₁)] at h₃
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hx' (hX.cascadeInner_mono (by omega) hlt h₃)
      · exact h₄ (hX.cascadeInner_mono (by omega) hlt hx)
    · rintro rfl
      exact ⟨⟨hi, hij⟩, cascadeInner_of_oldOrder_lt (Nat.lt_succ_of_le hi) ▸ hx, hx'⟩
  simp only [cascadeMarks, hf, image_singleton]
  simp only [mem_sdiff, hj, not_true_eq_false, and_false, ↓reduceIte, filter_false, image_empty,
    ite_self, union_empty]

/-- The regions of the indices `i < j` do not meet the complement of `Z''_j`. -/
private theorem filter_cascade_eq_empty (hx : x ∉ ℓ.cascadeInner P X (P.oldOrder n + m))
    [DecidablePred fun i' ↦
      x ∈ ℓ.reducedRegion P.toOperationParams X (i' + 1) \ ℓ.cascadeInner P X i'] :
    ((Ico (P.oldOrder n) (P.oldOrder n + m)).filter fun i' ↦
      x ∈ ℓ.reducedRegion P.toOperationParams X (i' + 1) \ ℓ.cascadeInner P X i') = ∅ := by
  refine filter_eq_empty_iff.2 fun i' hi' h ↦ hx ?_
  rw [mem_Ico] at hi'
  rw [mem_sdiff, ← cascadeInner_of_oldOrder_lt (Nat.lt_succ_of_le hi'.1)] at h
  exact hX.cascadeInner_mono (by omega) (by omega) h.1

/-- **The number of a site of `(X \ Ω_{j+1}) \ Z''_j` for `j ≤ n₀`** (Core, `def:cascade`(ii)). -/
theorem cascadeMarks_of_le_baseOrder (hj : P.oldOrder n + m ≤ P.baseOrder C n)
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxΩ : x ∉ ℓ.Ω (P.oldOrder n + m + 1))
    (hx : x ∉ ℓ.cascadeInner P X (P.oldOrder n + m)) :
    ℓ.cascadeMarks P X ε m x =
      {(P.oldOrder n + m, C.cascadeNumber ε (1 - P.β / 2) (P.oldOrder n + m))} := by
  classical
  simp only [cascadeMarks, hX.filter_cascade_eq_empty hx, image_empty, empty_union, hj, ↓reduceIte]
  simp only [mem_sdiff, hxX, hxΩ, hx, not_false_eq_true, and_self, ↓reduceIte]

/-- **The number of a site of `(X ∩ (Ω_l \ Ω_{l+1})) \ Z''_j` for `n₀ ≤ l ≤ j`, `j > n₀`** (Core,
`def:cascade`(iii)). -/
theorem cascadeMarks_of_baseOrder_lt (hj : P.baseOrder C n < P.oldOrder n + m) {l : ℕ}
    (hl : P.baseOrder C n ≤ l) (hlj : l ≤ P.oldOrder n + m)
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxl : x ∈ ℓ.cascadeDomain P X l)
    (hxΩ : x ∉ ℓ.Ω (l + 1)) (hx : x ∉ ℓ.cascadeInner P X (P.oldOrder n + m)) :
    ℓ.cascadeMarks P X ε m x = {(P.oldOrder n + m, C.cascadeNumber ε
      ((if P.oldOrder n + m = n ∧ n - 1 ≤ l then 3 else 1) * (1 - P.β / 2) *
        2 ^ (2 * (P.oldOrder n + m - l - 1))) (P.oldOrder n + m))} := by
  classical
  have hf : ((Icc (P.baseOrder C n) (P.oldOrder n + m)).filter fun l' ↦
      x ∈ ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.cascadeDomain P X l' \ ℓ.Ω (l' + 1))) \
        ℓ.cascadeInner P X (P.oldOrder n + m)) = {l} := by
    ext l'
    simp only [mem_filter, mem_Icc, mem_singleton, mem_sdiff, mem_inter, hxX, hx, true_and,
      not_false_eq_true, and_true]
    refine ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ?_, ?_⟩
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [cascadeDomain, ite_eq_right (by omega)] at hxl
        exact h₄ (ℓ.toDomainSeq.Ω_anti hlt hxl)
      · rw [cascadeDomain, ite_eq_right (by omega)] at h₃
        exact hxΩ (ℓ.toDomainSeq.Ω_anti hlt h₃)
    · rintro rfl
      exact ⟨⟨hl, hlj⟩, hxl, hxΩ⟩
  simp only [cascadeMarks, hX.filter_cascade_eq_empty hx, image_empty, empty_union, not_le.2 hj,
    ↓reduceIte, hf, image_singleton]

omit hX in
/-- A site of `X \ Ω_{j+1}`, `j ≥ n₀`, lies in `Ω_l \ Ω_{l+1}` for some `n₀ ≤ l ≤ j`, `Ω_{n₀}` read
as `X`. -/
theorem exists_mem_cascadeDomain {j : ℕ} (hj : P.baseOrder C n ≤ j)
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxΩ : x ∉ ℓ.Ω (j + 1)) :
    ∃ l, P.baseOrder C n ≤ l ∧ l ≤ j ∧ x ∈ ℓ.cascadeDomain P X l ∧ x ∉ ℓ.Ω (l + 1) := by
  classical
  have hex : ∃ l, P.baseOrder C n ≤ l ∧ x ∉ ℓ.Ω (l + 1) := ⟨j, hj, hxΩ⟩
  obtain ⟨h₁, h₂⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h₁, Nat.find_min' hex ⟨hj, hxΩ⟩, ?_, h₂⟩
  rw [cascadeDomain]
  split_ifs with h
  · exact hxX
  · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have := Nat.find_min hex hlt
    rw [not_and_not_right, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact this (by omega)

omit hX in
/-- A site outside `W_h^{∼1}` lies outside `Z''_j` or in one of the regions of the indices
`i < j`. -/
theorem notMem_cascadeInner_or_exists (hx : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    x ∉ ℓ.cascadeInner P X (P.oldOrder n + m) ∨ ∃ i, P.oldOrder n ≤ i ∧ i < P.oldOrder n + m ∧
      x ∈ ℓ.reducedRegion P.toOperationParams X (i + 1) ∧ x ∉ ℓ.cascadeInner P X i := by
  induction m with
  | zero => exact Or.inl (by rwa [add_zero, cascadeInner_oldOrder])
  | succ m ih =>
    rw [or_iff_not_imp_left, not_not,
      cascadeInner_of_oldOrder_lt (Nat.lt_add_of_pos_right m.succ_pos)]
    intro hx'
    rcases ih with h | ⟨i, h₁, h₂, h₃⟩
    · exact ⟨P.oldOrder n + m, by omega, by omega, hx', h⟩
    · exact ⟨i, h₁, by omega, h₃⟩

/-- **The sites with a number `N_m` are those of `X \ Ω_{j+1}` outside `W_h^{∼1}`** (Core, the proof
of `prop:preparatory-tests`, "The numbers of the cascade"): `j = h + m`. -/
theorem cascadeMarks_nonempty_iff :
    (ℓ.cascadeMarks P X ε m x).Nonempty ↔ x ∈ (C.pi n ℓ.ord_le).unionSites X ∧
      x ∉ ℓ.Ω (P.oldOrder n + m + 1) ∧ x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := by
  classical
  constructor
  · have hinner {i : ℕ} (hi : P.oldOrder n ≤ i) (h : x ∉ ℓ.cascadeInner P X i) :
        x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun hx ↦
      h (hX.cascadeInner_mono le_rfl hi (cascadeInner_oldOrder.ge hx))
    rintro ⟨s, hs⟩
    rw [cascadeMarks, mem_union, mem_image] at hs
    rcases hs with ⟨i, hi, -⟩ | hs
    · rw [mem_filter, mem_Ico, mem_sdiff] at hi
      obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1
        (hX.reducedRegion_subset_sdiff_Ω (Nat.lt_succ_of_le hi.1.1) hi.2.1)
      exact ⟨hxX, fun h ↦ hxΩ (ℓ.toDomainSeq.Ω_anti (by omega) h), hinner hi.1.1 hi.2.2⟩
    · split_ifs at hs with h₁ h₂
      · simp only [mem_sdiff] at h₂
        exact ⟨h₂.1.1, h₂.1.2, hinner (by omega) h₂.2⟩
      · exact absurd hs (notMem_empty _)
      · obtain ⟨l, hl, -⟩ := mem_image.1 hs
        simp only [mem_filter, mem_Icc, mem_sdiff, mem_inter] at hl
        exact ⟨hl.2.1.1, fun h ↦ hl.2.1.2.2 (ℓ.toDomainSeq.Ω_anti (by omega) h),
          hinner (by omega) hl.2.2⟩
  · rintro ⟨hxX, hxΩ, hx⟩
    rcases notMem_cascadeInner_or_exists (m := m) hx with h | ⟨i, h₁, h₂, h₃, h₄⟩
    · rcases le_or_gt (P.oldOrder n + m) (P.baseOrder C n) with hj | hj
      · exact hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ h ▸ singleton_nonempty _
      · obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_mem_cascadeDomain hj.le hxX hxΩ
        exact hX.cascadeMarks_of_baseOrder_lt hj h₁ h₂ hxX h₃ h₄ h ▸ singleton_nonempty _
    · exact hX.cascadeMarks_of_mem_reducedRegion h₁ h₂ h₃ h₄ ▸ singleton_nonempty _

/-- **A site of `X` outside the set below the regions of the index `l`** lies in the domain `Ω''_l`
of the `m`-th sequence, `h ≤ l ≤ h + m`. -/
theorem mem_stageΩ_of_notMem_cascadeInner {l : ℕ} (hl : P.oldOrder n ≤ l)
    (hlj : l ≤ P.oldOrder n + m) (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxW : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) (h : x ∉ ℓ.cascadeInner P X l) :
    x ∈ ℓ.stageΩ P.toOperationParams X m l := by
  rw [stageΩ_of_le hlj]
  rcases hl.eq_or_lt with rfl | hl
  · rw [reducedΩ_of_le_oldOrder le_rfl]
    by_contra hxh
    exact hxW (oldNbhd_mono zero_le_one (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxX, hxh⟩)))
  · rw [cascadeInner_of_oldOrder_lt hl] at h
    exact (mem_reducedΩ_iff_of_mem_unionSites hl hxX).2 h

/-! ### The room of the thresholds -/

/-- **The room at a site** (Core, the proof of `prop:preparatory-tests`, "The numbers of the
cascade", with `eq:preparatory-room` on `D_j`).  A site with a number `N_m` lies in a layer
`h ≤ l ≤ j` of the `m`-th sequence, `j = h + m`, it has a number `N_{m+1}`, and
`N_{m+1} + ¼β 2^{-(j-l)} ε_l (a₀/a_l)² ≤ N_m`, for `L ≥ 28` and `ε_{j+1} ≤ 2 ε_j`. -/
theorem exists_cascadeMarks_succ_add_le (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    (hε : ε (P.oldOrder n + m + 1) ≤ 2 * ε (P.oldOrder n + m))
    (hx : (ℓ.cascadeMarks P X ε m x).Nonempty) :
    ∃ l, P.oldOrder n ≤ l ∧ l ≤ P.oldOrder n + m ∧
      x ∈ ℓ.stageΩ P.toOperationParams X m l ∧ x ∉ ℓ.stageΩ P.toOperationParams X m (l + 1) ∧
        (ℓ.cascadeMarks P X ε (m + 1) x).Nonempty ∧
          ∀ s' ∈ ℓ.cascadeMarks P X ε (m + 1) x, ∃ s ∈ ℓ.cascadeMarks P X ε m x,
            s'.2 + C.cascadeNumber ε (P.β / 4 * 2⁻¹ ^ (P.oldOrder n + m - l)) l ≤ s.2 := by
  have hβ := P.β_pos
  have hβ' := P.β_le
  obtain ⟨hxX, hxΩ, hxW⟩ := hX.cascadeMarks_nonempty_iff.1 hx
  rcases notMem_cascadeInner_or_exists (m := m) hxW with hxj | ⟨i, hi, hij, hxi, hxi'⟩
  swap
  · -- the layers `i < j`
    refine ⟨i, hi, hij.le, hX.mem_stageΩ_of_notMem_cascadeInner hi hij.le hxX hxW hxi', ?_, ?_⟩
    · rw [stageΩ_of_le hij, mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX, not_not]
      exact hxi
    rw [hX.cascadeMarks_of_mem_reducedRegion hi hij hxi hxi',
      hX.cascadeMarks_of_mem_reducedRegion hi (by omega) hxi hxi']
    refine ⟨singleton_nonempty _, fun s' hs' ↦ ⟨_, mem_singleton_self _, ?_⟩⟩
    obtain rfl := mem_singleton.1 hs'
    obtain ⟨k, hk⟩ : ∃ k, P.oldOrder n + m - i = k := ⟨_, rfl⟩
    have hk' : P.oldOrder n + (m + 1) - i = k + 1 := by omega
    have h2 : (0 : ℝ) < 2⁻¹ ^ k := by positivity
    have h2' : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq : (1 : ℝ) ≤ 2 ^ (2 * (i - P.baseOrder C n - 1)) := one_le_pow₀ one_le_two
    simp only [hk, hk']
    refine CubeSystem.cascadeNumber_add_le (mul_nonneg ?_ (by positivity)) (by positivity) ?_
    · have : (0 : ℝ) ≤ P.β * 2⁻¹ ^ (k + 1 + 1) := by positivity
      linarith
    · have := le_mul_of_one_le_right (show 0 ≤ P.β / 4 * 2⁻¹ ^ k by positivity) hq
      rw [pow_succ _ (k + 1), pow_succ]
      linarith
  -- the layer `j`
  refine ⟨_, le_self_add, le_rfl,
    hX.mem_stageΩ_of_notMem_cascadeInner le_self_add le_rfl hxX hxW hxj,
    by rwa [stageΩ_of_gt (by omega)], ?_⟩
  rw [Nat.sub_self, pow_zero, mul_one]
  have hn₀ := hX.isActive.baseOrder_add_one_lt
  by_cases hxZ : x ∈ ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + m + 1)
  · -- outside `D_j`, in `Z''_{j+1}`
    rw [hX.cascadeMarks_of_mem_reducedRegion (m := m + 1) le_self_add (by omega) hxZ hxj]
    refine ⟨singleton_nonempty _, fun s' hs' ↦ ?_⟩
    obtain rfl := mem_singleton.1 hs'
    rw [show P.oldOrder n + (m + 1) - (P.oldOrder n + m) + 1 = 2 by omega]
    rcases le_or_gt (P.oldOrder n + m) (P.baseOrder C n) with hj | hj
    · rw [hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ hxj]
      refine ⟨_, mem_singleton_self _, ?_⟩
      rw [show P.oldOrder n + m - P.baseOrder C n - 1 = 0 by omega]
      exact CubeSystem.cascadeNumber_add_le (by linarith) (by linarith) (by linarith)
    · have hxΩ₀ : x ∉ ℓ.Ω (P.baseOrder C n + 1) := by
        have h := hX.reducedRegion_mono (by omega) (show P.oldOrder n + m + 1 ≤ n from hm) hxZ
        rw [hX.reducedRegion_self] at h
        have h' := oldNbhd_mono (by norm_num : 3 ≤ 8) h
        rw [← hX.sdiff_Ω _ hX.isActive.oldOrder_lt_baseOrder.le (by omega)] at h'
        exact (mem_sdiff.1 h').2
      rw [hX.cascadeMarks_of_baseOrder_lt hj le_rfl hj.le hxX
        (by rwa [cascadeDomain, ite_eq_left rfl]) hxΩ₀ hxj]
      refine ⟨_, mem_singleton_self _, ?_⟩
      have hq : (1 : ℝ) ≤ 2 ^ (2 * (P.oldOrder n + m - P.baseOrder C n - 1)) :=
        one_le_pow₀ one_le_two
      rw [ite_eq_right (by omega)]
      refine CubeSystem.cascadeNumber_add_le (mul_nonneg (by linarith) (by positivity))
        (by linarith) ?_
      nlinarith
  · -- on `D_j`
    have hxZ' : x ∉ ℓ.cascadeInner P X (P.oldOrder n + (m + 1)) := by
      rwa [cascadeInner_of_oldOrder_lt (Nat.lt_add_of_pos_right m.succ_pos)]
    have hxΩ' : x ∉ ℓ.Ω (P.oldOrder n + (m + 1) + 1) := fun h ↦ hxΩ (ℓ.Ω_succ_subset _ h)
    -- a number at the scale `j + 1` with at most twelve times the coefficient at the scale `j`
    have key {c c' : ℝ} (hc : 7 / 8 ≤ c) (hc' : 0 ≤ c') (h : c' ≤ 12 * c) :
        C.cascadeNumber ε c' (P.oldOrder n + (m + 1)) +
          C.cascadeNumber ε (P.β / 4) (P.oldOrder n + m) ≤
            C.cascadeNumber ε c (P.oldOrder n + m) := by
      refine (add_le_add_left (CubeSystem.cascadeNumber_succ_le hc' hε) _).trans
        (CubeSystem.cascadeNumber_add_le (by positivity) (by linarith) ?_)
      have hL' : (784 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
        have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
        nlinarith
      have : 2 * c' / (C.L : ℝ) ^ 2 ≤ 2 * (12 * c) / 784 := by gcongr
      linarith
    rcases lt_trichotomy (P.oldOrder n + m) (P.baseOrder C n) with hj | hj | hj
    · rw [hX.cascadeMarks_of_le_baseOrder (m := m + 1) (by omega) hxX hxΩ' hxZ',
        hX.cascadeMarks_of_le_baseOrder hj.le hxX hxΩ hxj]
      refine ⟨singleton_nonempty _, fun s' hs' ↦ ⟨_, mem_singleton_self _, ?_⟩⟩
      obtain rfl := mem_singleton.1 hs'
      exact key (by linarith) (by linarith) (by linarith)
    · rw [hX.cascadeMarks_of_baseOrder_lt (m := m + 1) (by omega) hj.ge (by omega) hxX
          (by rwa [cascadeDomain, ite_eq_left hj]) hxΩ hxZ',
        hX.cascadeMarks_of_le_baseOrder hj.le hxX hxΩ hxj]
      refine ⟨singleton_nonempty _, fun s' hs' ↦ ⟨_, mem_singleton_self _, ?_⟩⟩
      obtain rfl := mem_singleton.1 hs'
      rw [show P.oldOrder n + (m + 1) - (P.oldOrder n + m) - 1 = 0 by omega,
        ite_eq_right (by omega)]
      exact key (by linarith) (by linarith) (by linarith)
    · obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_mem_cascadeDomain hj.le hxX hxΩ
      rw [hX.cascadeMarks_of_baseOrder_lt (m := m + 1) (by omega) h₁ (by omega) hxX h₃ h₄ hxZ',
        hX.cascadeMarks_of_baseOrder_lt hj h₁ h₂ hxX h₃ h₄ hxj]
      refine ⟨singleton_nonempty _, fun s' hs' ↦ ⟨_, mem_singleton_self _, ?_⟩⟩
      obtain rfl := mem_singleton.1 hs'
      rw [ite_eq_right (c := P.oldOrder n + m = n ∧ _) (by omega)]
      have hq : (1 : ℝ) ≤ 2 ^ (2 * (P.oldOrder n + m - l - 1)) := one_le_pow₀ one_le_two
      have hq' : (2 : ℝ) ^ (2 * (P.oldOrder n + (m + 1) - l - 1)) ≤
          4 * 2 ^ (2 * (P.oldOrder n + m - l - 1)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
      have h3 : (if P.oldOrder n + (m + 1) = n ∧ n - 1 ≤ l then (3 : ℝ) else 1) ≤ 3 := by
        split_ifs <;> norm_num
      have h0 : (0 : ℝ) ≤ if P.oldOrder n + (m + 1) = n ∧ n - 1 ≤ l then 3 else 1 := by
        split_ifs <;> norm_num
      have hb : (0 : ℝ) ≤ 1 - P.β / 2 := by linarith
      refine key (by nlinarith) (by positivity) ?_
      calc _ ≤ 3 * (1 - P.β / 2) * (4 * 2 ^ (2 * (P.oldOrder n + m - l - 1))) := by gcongr
        _ = 12 * (1 * (1 - P.β / 2) * 2 ^ (2 * (P.oldOrder n + m - l - 1))) := by ring

/-- **The room of a plaquette** (Core, the proof of `prop:preparatory-tests`(i), "We claim that
`T_m(p) - T_{m+1}(p) ≥ ¼β 2^{-(j-i)} ε_i (a₀/a_i)²`"): a plaquette with a finite threshold `T_m(p)`
has a corner, in a layer `h ≤ l ≤ j` of the `m`-th sequence, `j = h + m`, with
`T_{m+1}(p) + ¼β 2^{-(j-l)} ε_l (a₀/a_l)² ≤ T_m(p)`. -/
theorem exists_cascadeThreshold_succ_add_le (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    (hε : ε (P.oldOrder n + m + 1) ≤ 2 * ε (P.oldOrder n + m)) {p : Site C.size × Fin 4 × Fin 4}
    (hp : ℓ.cascadeThreshold P X ε m p ≠ ⊤) :
    ∃ x ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ l, P.oldOrder n ≤ l ∧ l ≤ P.oldOrder n + m ∧
      x ∈ ℓ.stageΩ P.toOperationParams X m l ∧ x ∉ ℓ.stageΩ P.toOperationParams X m (l + 1) ∧
        ℓ.cascadeThreshold P X ε (m + 1) p +
          C.cascadeNumber ε (P.β / 4 * 2⁻¹ ^ (P.oldOrder n + m - l)) l ≤
            ℓ.cascadeThreshold P X ε m p := by
  have hne := not_imp_comm.1 (cascadeThreshold_eq_top (ℓ := ℓ) (X := X) (ε := ε)) hp
  have hne' : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X ε (m + 1) x).Nonempty :=
    fun x hx ↦ by
      obtain ⟨-, -, -, -, -, h, -⟩ := hX.exists_cascadeMarks_succ_add_le hL hm hε (hne x hx)
      exact h
  obtain ⟨x, hx, hxT⟩ := exists_mem_eq_sup (plaqCorners p.1 p.2.1 p.2.2)
    ⟨p.1, by simp [plaqCorners]⟩ fun x ↦ (ℓ.cascadeMarks P X ε (m + 1) x).sup Prod.snd
  obtain ⟨l, h₁, h₂, h₃, h₄, hne₁, h⟩ := hX.exists_cascadeMarks_succ_add_le hL hm hε (hne x hx)
  obtain ⟨s', hs', hsT⟩ := exists_mem_eq_sup _ hne₁ Prod.snd
  obtain ⟨s, hs, hle⟩ := h s' hs'
  refine ⟨x, hx, l, h₁, h₂, h₃, h₄, ?_⟩
  rw [cascadeThreshold_of_forall_nonempty hne', cascadeThreshold_of_forall_nonempty hne, hxT, hsT]
  exact hle.trans ((le_sup (f := Prod.snd) hs).trans
    (le_sup (f := fun x ↦ (ℓ.cascadeMarks P X ε m x).sup Prod.snd) hx))

omit hX in
/-- A plaquette with a finite threshold `T_m(p)` has an index `h ≤ i ≤ j` of the factor `ε_i`. -/
theorem exists_hasCascadeIndex {p : Site C.size × Fin 4 × Fin 4}
    (hp : ℓ.cascadeThreshold P X ε m p ≠ ⊤) :
    ∃ i, P.oldOrder n ≤ i ∧ i ≤ P.oldOrder n + m ∧ ℓ.HasCascadeIndex P X ε m p i := by
  classical
  have hne := not_imp_comm.1 (cascadeThreshold_eq_top (ℓ := ℓ) (X := X) (ε := ε)) hp
  obtain ⟨x, hx, hxT⟩ := exists_mem_eq_sup (plaqCorners p.1 p.2.1 p.2.2)
    ⟨p.1, by simp [plaqCorners]⟩ fun x ↦ (ℓ.cascadeMarks P X ε m x).sup Prod.snd
  obtain ⟨s, hs, hsT⟩ := exists_mem_eq_sup _ (hne x hx) Prod.snd
  refine ⟨s.1, ?_, ?_, x, hx, ?_⟩
  rotate_left 2
  · rwa [cascadeThreshold_of_forall_nonempty hne, hxT, hsT]
  all_goals
    simp only [cascadeMarks, mem_union, mem_image, mem_filter, mem_Ico] at hs
    rcases hs with ⟨i, hi, rfl⟩ | hs
    · first | exact hi.1.1 | exact hi.1.2.le
    · split_ifs at hs
      · obtain rfl := mem_singleton.1 hs
        first | exact le_self_add | exact le_rfl
      · exact absurd hs (notMem_empty _)
      · obtain ⟨-, -, rfl⟩ := mem_image.1 hs
        first | exact le_self_add | exact le_rfl

/-! ### The functions of the cascade and the plaquettes -/

section Function

variable (hL : 28 ≤ C.L) {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {𝔫 : StageNumbers C G}
  {W W' : Data G C.toScales}

/-- The first corner of a plaquette of `X^{∼-1}` lies in a cube of `𝗌_i` in `X`, for `i ≤ n`: the
cubes of the cascade test all these plaquettes. -/
theorem cubeOf_mem_inner_of_mem_plaquettesIn {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.componentInterior X)) {i : ℕ} (hi : i ≤ n) :
    (C.s i (hi.trans ℓ.ord_le)).cubeOf p.1 ∈
      (C.s i (hi.trans ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X) :=
  CubeGrid.mem_inner.2 (hX.isUnion_r.of_dvd
    ((C.s_side_dvd_r _).trans (CubeSystem.r_side_dvd_r_of_le hi ℓ.ord_le)) _
      (CubeGrid.shrinkSites_subset _ _
        ((mem_plaquettesIn.1 hp).2 (by simp [plaqCorners]))))

/-- **The plaquettes where `χ^{(m)}_X` does not vanish** (Core, `eq:preparatory-cascade`): those of
`X^{∼-1}` with a finite threshold are at most `(1 + κ_c)^{N-m+1} T_m(p)`. -/
theorem plaqDev_le_of_cascadeFunction_ne_zero (hκ : 0 < 𝔫.κs) (hm : P.oldOrder n + m ≤ n)
    (h : hX.cascadeFunction hL 𝔫 m W ≠ 0)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X))
    (hT : ℓ.cascadeThreshold P X 𝔫.ε m p ≠ ⊤) :
    (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m + 1)) *
        ℓ.cascadeThreshold P X 𝔫.ε m p := by
  classical
  have hκc := P.cascadeSoftness_pos hκ
  obtain ⟨i, hi, hij, hidx⟩ := exists_hasCascadeIndex hT
  have hin : i ∈ Icc (P.oldOrder n) n := mem_Icc.2 ⟨hi, hij.trans hm⟩
  have h₁ := prod_ne_zero_iff.1 h ⟨i, hin⟩ (mem_attach _ _)
  have h₂ := (softProduct_ne_zero_iff hκc (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 h₁ _ (hX.cubeOf_mem_inner_of_mem_plaquettesIn hp (hij.trans hm))
  have hreg : hX.IsStageRegular hL 𝔫 m W := by
    by_contra hreg
    rw [hX.cascadeTest_of_not_isStageRegular hL 𝔫 hreg] at h₂
    exact not_top_lt h₂
  simp only [cascadeTest, hreg, ↓reduceIte] at h₂
  have h₃ := (le_sup (f := fun p ↦ (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) /
    ℓ.cascadeThreshold P X 𝔫.ε m p)
      (mem_filter.2 ⟨hp, CubeGrid.mem_sites_cubeOf _, hidx⟩)).trans h₂.le
  have hc : (1 + ENNReal.ofReal (P.cascadeSoftness 𝔫.κs)) *
      ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) =
        ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m + 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκc.le,
      ← ENNReal.ofReal_mul (by positivity), pow_succ']
  rw [hc] at h₃
  exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')).1 h₃

/-- **`χ^{(m)}_X = 1`** (Core, `def:cascade`, the remark after it) where `U^{(m)}_{n,X}` is defined
and its plaquettes in `X^{∼-1}` with a finite threshold are at most `(1 + κ_c)^{N-m} T_m(p)`. -/
theorem cascadeFunction_eq_one (hκ : 0 < 𝔫.κs) (hreg : hX.IsStageRegular hL 𝔫 m W)
    (h : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), ℓ.cascadeThreshold P X 𝔫.ε m p ≠ ⊤ →
      (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) *
          ℓ.cascadeThreshold P X 𝔫.ε m p) :
    hX.cascadeFunction hL 𝔫 m W = 1 := by
  classical
  refine prod_eq_one fun i _ ↦ prod_eq_one fun c _ ↦
    softChi_eq_one (P.cascadeSoftness_pos hκ) (ENNReal.div_le_of_le_mul ?_)
  simp only [cascadeTest, hreg, ↓reduceIte, one_mul]
  refine Finset.sup_le fun p hp ↦ ENNReal.div_le_of_le_mul ?_
  by_cases hT : ℓ.cascadeThreshold P X 𝔫.ε m p = ⊤
  · have := P.cascadeSoftness_pos hκ
    rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  · exact h p (mem_filter.1 hp).1 hT

/-- **One step of the cascade** (Core, the proof of `prop:preparatory-tests`(i)): if
`χ^{(m+1)}_X` does not vanish at the data `W'`, and the plaquettes of `U^{(m)}_{n,X}(W)` with a
finite threshold exceed those of `U^{(m+1)}_{n,X}(W')` by at most the room
`¼β 2^{-(j-l)} ε_l (a₀/a_l)²` of the layer `l` of each corner, `j = h + m`, then `χ^{(m)}_X = 1` at
`W`.  That `U^{(m)}_{n,X}(W)` is defined is a hypothesis. -/
theorem cascadeFunction_eq_one_of_succ_ne_zero (hκ : 0 < 𝔫.κs) (hm : P.oldOrder n + m < n)
    (hε : 𝔫.ε (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ε (P.oldOrder n + m))
    (h : hX.cascadeFunction hL 𝔫 (m + 1) W' ≠ 0) (hreg : hX.IsStageRegular hL 𝔫 m W)
    (hle : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), ℓ.cascadeThreshold P X 𝔫.ε m p ≠ ⊤ →
      ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ l, P.oldOrder n ≤ l →
      l ≤ P.oldOrder n + m → x ∈ ℓ.stageΩ P.toOperationParams X m l →
      x ∉ ℓ.stageΩ P.toOperationParams X m (l + 1) →
        (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) ≤
          plaqDev ((hX.stageMinimiser hL 𝔫 (m + 1) W').extend 1) p +
            C.cascadeNumber 𝔫.ε (P.β / 4 * 2⁻¹ ^ (P.oldOrder n + m - l)) l) :
    hX.cascadeFunction hL 𝔫 m W = 1 := by
  refine hX.cascadeFunction_eq_one hL hκ hreg fun p hp hT ↦ ?_
  obtain ⟨x, hx, l, h₁, h₂, h₃, h₄, hroom⟩ := hX.exists_cascadeThreshold_succ_add_le hL hm hε hT
  have hT' := ne_top_of_le_ne_top hT (le_self_add.trans hroom)
  have hle' := hX.plaqDev_le_of_cascadeFunction_ne_zero hL hκ (m := m + 1) (by omega) h hp hT'
  rw [show P.depth - (m + 1) + 1 = P.depth - m by grind [OperationParams.oldOrder]] at hle'
  have hone : 1 ≤ ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) :=
    ENNReal.one_le_ofReal.2 (one_le_pow₀ (by linarith [P.cascadeSoftness_pos hκ]))
  calc _ ≤ _ := hle p hp hT x hx l h₁ h₂ h₃ h₄
    _ ≤ ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) *
          ℓ.cascadeThreshold P X 𝔫.ε (m + 1) p +
        ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) *
          C.cascadeNumber 𝔫.ε (P.β / 4 * 2⁻¹ ^ (P.oldOrder n + m - l)) l :=
        add_le_add hle' (le_mul_of_one_le_left zero_le hone)
    _ ≤ _ := by
        rw [← mul_add]
        gcongr

end Function

end IsSmallOld

end Label

end CoreLean.WilsonLoop
