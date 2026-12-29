module

public import CoreLean.WilsonLoop.Core.CreatedInvariance
public import CoreLean.WilsonLoop.Core.CubeDataRegular
public import CoreLean.WilsonLoop.Core.TestedCube
public import CoreLean.WilsonLoop.Core.TwoMinimisers

@[expose] public section

/-!
# The plaquette test of the scale `n` from the tests of a step

Core, the proof of `lem:old-tests`(i): for a cube `□` of `𝗌_n` in a cube `□'` of `𝗌_{n+1}` whose tests pass, the minimiser of `□` for `V_n` is compared with the minimiser of `□'` for `M(V_n)`.
Their averages of the order `n` near `□` are `V_n` and the reference field `V^{(n)}_{□'}`, which are close; the averages at the other layers differ by a small number, and are far from `□`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid DomainSeq Cubes

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Geometry -/

/-- The enlargements of a cube of `𝗌_n` lie in those of a cube of `𝗌_{n+1}` which contains it. -/
theorem cubeSupport_subset_cubeSupport_succ {C : CubeSystem} {n : ℕ} {hk : n < C.k} {c : (C.s n hk.le).Idx} {c' : (C.s (n + 1) hk).Idx}
    (hcc : (C.s n hk.le).sites c ⊆ (C.s (n + 1) hk).sites c') (l : ℕ) : cubeSupport C n hk.le c l ⊆ cubeSupport C (n + 1) hk c' l := by
  have hdvd : (C.m n hk.le).side ∣ (C.m (n + 1) hk).side := by
    rw [C.m_side, C.m_side, CubeSystem.M₂, CubeSystem.R, CubeSystem.R, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by have := C.eR_le_succ n hk; omega)
  refine (unionSites_subset_cover hdvd _).trans (unionSites_mono ((cover_enlargeIter_subset hdvd l _).trans (enlargeIter_mono (fun Q hQ => ?_) l)))
  obtain ⟨q, hq, rfl⟩ := mem_cover.1 hQ
  rw [mem_refine, Finset.mem_singleton] at hq ⊢
  have h1 : (C.m n hk.le).centre q ∈ (C.s n hk.le).sites c := mem_sites.2 ((cubeOf_centre_eq_parent (C.m_side_dvd_s hk.le) q).trans hq)
  have h2 := mem_sites.1 (hcc h1)
  rw [← cubeOf_centre_eq_parent hdvd q, parent_cubeOf (C.m_side_dvd_s hk)]
  exact h2

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The margin of a minimal sequence about a cube** (Core, the remark after `def:minimal-sequence`): the points off the domain `Ω_j` of `□^{∼(l+1)}` are far from `□^{∼l}`. -/
theorem FitsCubes.distGE_minimalDomain {K : MinimiserConstants G r L} {C : CubeSystem} {eMc : ℕ} (hF : K.FitsCubes C eMc) (heMc : eMc ≤ C.mT) {j : ℕ} {hj : j ≤ C.k} (hR : 20 ≤ C.R j)
    (c : (C.s j hj).Idx) (l : ℕ) :
    DistGE ((C.M₂ * C.R j - 20 * C.M₂) * C.L ^ j) (minimalDomain C.toScales eMc K.M₁ (cubeSupport C j hj c (l + 1)) j)ᶜ (cubeSupport C j hj c l) := by
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · rw [minimalDomain_zero, Finset.compl_univ]
    exact fun x hx => absurd hx (Finset.notMem_empty x)
  have hfit : eMc + j ≤ C.mT + C.k := by omega
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hF.mul_le
  have h1 : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hF.le_eM₂
  have h3 := C.three_le_L
  have h4 : C.L * C.L ^ (j - 1) = C.L ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj0]
  have h5 : 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (j - 1) ≤ 20 * C.M₂ * C.L ^ j :=
    calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (j - 1) ≤ 20 * C.L * C.M₂ * C.L ^ (j - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
      _ = 20 * C.M₂ * (C.L * C.L ^ (j - 1)) := by ring
      _ = 20 * C.M₂ * C.L ^ j := by rw [h4]
  have h6 := distGE_unionSites_enlargeIter (C.m j hj) (refine (C.m j hj) (C.s j hj) {c}) l 1
  rw [C.m_side, one_mul] at h6
  refine DistGE.compl_of_forall_distGE_mem (D := 20 * C.M₂ * C.L ^ j) (X := cubeSupport C j hj c (l + 1))
    (fun w hw => subset_minimalDomain_of_distGE_two_mul hM₁ hfit (hw.mono h5 Finset.Subset.rfl Finset.Subset.rfl) (Finset.mem_singleton_self w)) ?_
  rw [← Nat.add_mul, Nat.add_sub_cancel' (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hR)]
  exact h6.symm

end MinimiserConstants

/-! ### The data of cubes of two orders -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The data of two cubes of the orders `n` and `n + 1` at a lower layer** differ at a bond by at most the difference of the data of the order `n` at the bond of the cells of its ends. -/
theorem norm_cubeData_sub_le {C : CubeSystem} {hr : G.IsLogRadius r} {n : ℕ} (hk : n < C.k) (V : GField G (C.cellNum n)) (V' : GField G (C.cellNum (n + 1))) {i : ℕ} (hi : i ≤ n)
    (ν : Fin 4) (x : Site (C.cellNum i)) {s : ℝ} (hs : 0 ≤ s)
    (h : (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) (x + unit _ ν : Site (C.cellNum i)) : Site (C.cellNum n)) =
        (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) x : Site (C.cellNum n)) + unit _ ν →
      ‖((V ν (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) x) : GLN) : Mat) - (cubeData C hr (n + 1) hk V' n ν (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) x) : GLN)‖ ≤ s) :
    ‖((cubeData C hr n hk.le V i ν x : GLN) : Mat) - (cubeData C hr (n + 1) hk V' i ν x : GLN)‖ ≤ s := by
  have hik := hi.trans hk.le
  have hdvd := C.cells_side_dvd_cells hik hk.le hi
  have hdvd' := C.cells_side_dvd_cells hk.le hk n.le_succ
  have e1 : cubeData C hr n hk.le V i = gridExt (C.cellsOn hi hk.le) V := (dite_eq_left hik).trans (fieldAverage_straightExt C.toScales hr hi hk.le V).1
  have e2 : cubeData C hr (n + 1) hk V' i = gridExt (C.cellsOn (hi.trans n.le_succ) hk) V' := (dite_eq_left hik).trans (fieldAverage_straightExt C.toScales hr (hi.trans n.le_succ) hk V').1
  have e3 : cubeData C hr (n + 1) hk V' n = gridExt (C.cellsOn n.le_succ hk) V' := (dite_eq_left hk.le).trans (fieldAverage_straightExt C.toScales hr n.le_succ hk V').1
  have hPP : ∀ y : Site (C.cellNum i), parent (C.cells n hk.le) (C.cells (n + 1) hk) (parent (C.cells i hik) (C.cells n hk.le) y) = parent (C.cells i hik) (C.cells (n + 1) hk) y := fun y => by
    rw [← cubeOf_centre_eq_parent hdvd y, parent_cubeOf hdvd', cubeOf_centre_eq_parent (hdvd.trans hdvd') y]
  have hone : ∀ {l m : ℕ} (hlm : l ≤ m) (hm : m ≤ C.k) (W : GField G (C.cellNum m)) (y : Site (C.cellNum l)),
      parent (C.cells l (hlm.trans hm)) (C.cells m hm) y = parent (C.cells l (hlm.trans hm)) (C.cells m hm) (y + unit (C.cellNum l) ν : Site (C.cellNum l)) →
        gridExt (C.cellsOn hlm hm) W ν y = 1 := fun hlm hm W y he =>
    ite_eq_left ((C.cubeOf_cellsOn_eq_parent hlm hm y).trans (he.trans
        (C.cubeOf_cellsOn_eq_parent hlm hm _).symm))
  have hne : ∀ {l m : ℕ} (hlm : l ≤ m) (hm : m ≤ C.k) (W : GField G (C.cellNum m)) (y : Site (C.cellNum l)),
      parent (C.cells l (hlm.trans hm)) (C.cells m hm) y ≠ parent (C.cells l (hlm.trans hm)) (C.cells m hm) (y + unit (C.cellNum l) ν : Site (C.cellNum l)) →
        gridExt (C.cellsOn hlm hm) W ν y = W ν (parent (C.cells l (hlm.trans hm)) (C.cells m hm) y) := fun hlm hm W y he =>
    (ite_eq_right fun h' => he ((C.cubeOf_cellsOn_eq_parent hlm hm y).symm.trans (h'.trans
        (C.cubeOf_cellsOn_eq_parent hlm hm _)))).trans (congrArg (W ν)
        (C.cubeOf_cellsOn_eq_parent hlm hm y))
  rw [e3] at h
  rw [e1, e2]
  by_cases hp : parent (C.cells i hik) (C.cells n hk.le) x = parent (C.cells i hik) (C.cells n hk.le) (x + unit (C.cellNum i) ν : Site (C.cellNum i))
  · rw [hone hi hk.le V x hp, hone (hi.trans n.le_succ) hk V' x ((hPP x).symm.trans ((congrArg _ hp).trans (hPP _))), sub_self, norm_zero]
    exact hs
  · have h1 := (parent_add_unit hdvd x ν).resolve_left fun h1 => hp h1.symm
    have h2 := h h1
    have h3 : gridExt (C.cellsOn (hi.trans n.le_succ) hk) V' ν x = gridExt (C.cellsOn n.le_succ hk) V' ν (parent (C.cells i hik) (C.cells n hk.le) x) := by
      have h4 := (congrArg (parent (C.cells n hk.le) (C.cells (n + 1) hk)) h1).symm.trans (hPP (x + unit (C.cellNum i) ν : Site (C.cellNum i)))
      by_cases hq : parent (C.cells i hik) (C.cells (n + 1) hk) x = parent (C.cells i hik) (C.cells (n + 1) hk) (x + unit (C.cellNum i) ν : Site (C.cellNum i))
      · exact (hone (hi.trans n.le_succ) hk V' x hq).trans (hone n.le_succ hk V' _ ((hPP x).trans (hq.trans h4.symm))).symm
      · exact ((hne (hi.trans n.le_succ) hk V' x hq).trans (congrArg (V' ν) (hPP x).symm)).trans (hne n.le_succ hk V' _ fun h5 => hq ((hPP x).symm.trans (h5.trans h4))).symm
    rw [hne hi hk.le V x hp, h3]
    exact h2

namespace MinimiserConstants

variable [NeZero N]

/-- **The plaquette test of a cube of `𝗌_n` in a cube of `𝗌_{n+1}` whose tests pass** (see the head of the file). -/
theorem exists_cubeTest_le [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c₀ C₁ δ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < δ ∧
      ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k}, 40 ≤ C.R n → 20 ≤ C.R (n + 1) →
      ∀ {V : GField G (C.cellNum n)} (c : (C.s n hk.le).Idx) (c' : (C.s (n + 1) hk).Idx), (C.s n hk.le).sites c ⊆ (C.s (n + 1) hk).sites c' →
      ∀ {a t b : ℝ}, 0 ≤ a → a ≤ c₀ → 0 ≤ t → t ≤ c₀ → 0 ≤ b → b ≤ c₀ → K.IsTested hr hG C eMc heMc n hk c' V a t →
      (∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c' 4 → (plaqDev (stepAverage C.toScales hr n hk V) p : ℝ) ≤ b) →
      (∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites n hk.le p ⊆ cubeSupport C n hk.le c 4 → (plaqDev V p : ℝ) ≤ b) →
      cubeTest C hr eMc K.M₁ heMc n hk.le c hG K.a₀v K.a₁v V ≤ ENNReal.ofReal (a / (C.L : ℝ) ^ 2 + C₁ * (t + Real.exp (-δ * (C.M₂ * C.R n)) * (b + t))) := by
  obtain ⟨e₀, R₀, δ, C₂, hδ, hC₂, H₂⟩ := exists_norm_sub_le_of_close (G := G) hr hG L
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := exists_norm_sub_cubeField_le (G := G) hr hG L
  obtain ⟨cs, Cs, hcs, hCs, H₄⟩ := exists_cubeField_spec (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR => ?_⟩
  obtain ⟨c₅, hc₅, H₅⟩ := H₂ K hK he hR
  have hB := K.B₃_pos
  have hC₃0 : 0 < C₃ := one_pos.trans_le hC₃
  set T : ℝ := C₃ + 3 * Cs * K.B₃ with hTdef
  have hT0 : 0 < T := by positivity
  refine ⟨min (min c₃ (c₃ / K.B₃)) (min (min c₅ (c₅ / (2 * T))) (min (cs / K.B₃) K.a₁v)), C₂ * (C₃ + 2 * T * Real.exp (2 * δ)), δ / 2,
    lt_min (lt_min hc₃ (by positivity)) (lt_min (lt_min hc₅ (by positivity)) (lt_min (by positivity) K.a₁v_pos)), by positivity, half_pos hδ, ?_⟩
  intro C eMc hF heMc n hk hRn hRn1 V c c' hcc a t b ha hac ht htc hb hbc hT hP' hP
  obtain rfl := hF.L_eq
  have hb₁ : K.B₃ * b ≤ c₃ := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hb₂ : b ≤ c₅ := hbc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hb₃ : K.B₃ * b ≤ cs := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb₄ : b ≤ K.a₁v := hbc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbT := (le_div_iff₀ (mul_pos two_pos hT0)).1 (hbc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have htT := (le_div_iff₀ (mul_pos two_pos hT0)).1 (htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have ht₁ : t ≤ c₃ := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  set V' := stepAverage C.toScales hr n hk V with hV'
  -- the two sequences, their supports, and their data
  have hD₁ : K.Fits (cubeSeq C eMc K.M₁ heMc n hk.le c) := fits_cubeSeq rfl hF.mul_le
  have hD₂ : K.Fits (cubeSeq C eMc K.M₁ heMc (n + 1) hk c') := fits_cubeSeq rfl hF.mul_le
  have heM₁ : K.eM₁ ≤ C.mT + C.k := DomainSeq.FitsBlock.eM₁_le_add hD₁
  have hreg₁ : IsRegularData hr (cubeSeq C eMc K.M₁ heMc n hk.le c) (cubeSupport C n hk.le c 4) (cubeData C hr n hk.le V) b :=
    isRegularData_cubeData hr hk.le _ (fun i hi => minimalΩ_of_lt hi) (isUnion_cubeSupport C n hk.le c 4) hb hP
  have hreg₂ : IsRegularData hr (cubeSeq C eMc K.M₁ heMc (n + 1) hk c') (cubeSupport C (n + 1) hk c' 4) (cubeData C hr (n + 1) hk V') b :=
    isRegularData_cubeData hr hk _ (fun i hi => minimalΩ_of_lt hi) (isUnion_cubeSupport C (n + 1) hk c' 4) hb hP'
  obtain ⟨-, hA₁, -, hL₁⟩ := H₄ hK hF (heMc := heMc) (by omega : 20 ≤ C.R n) c hb hb₄ hreg₁
  obtain ⟨hQ₂, hA₂, -, hL₂⟩ := H₄ hK hF (heMc := heMc) hRn1 c' hb hb₄ hreg₂
  set F₁ := K.cubeField hr hG C eMc heMc n hk.le c V with hF₁
  set F₂ := K.cubeField hr hG C eMc heMc (n + 1) hk c' V' with hF₂
  obtain ⟨hcl, -⟩ := H₃ hK hF hRn1 ha ht ht₁ hT (mul_nonneg hB.le hb) hb₁ (isUnion_cubeSupport C (n + 1) hk c' 2) Finset.Subset.rfl hQ₂
  -- the sequence of `□^{∼2}`
  set Y := cubeSupport C n hk.le c 2 with hY
  have hYY : Y ⊆ cubeSupport C (n + 1) hk c' 2 := cubeSupport_subset_cubeSupport_succ hcc 2
  have hY4 : Y ⊆ cubeSupport C n hk.le c 4 := cubeSupport_mono C n hk.le c (by norm_num)
  have hY4' : Y ⊆ cubeSupport C (n + 1) hk c' 4 := hYY.trans (cubeSupport_mono C (n + 1) hk c' (by norm_num))
  set D' : DomainSeq C.toScales eMc heMc 27 := minimalSeq C.toScales eMc K.M₁ Y heMc n hk.le with hD'
  have hF' : K.Fits D' := fits_of_le rfl heMc hF.mul_le (by norm_num) le_rfl _
  have hg : eMc + 1 ≤ C.mT + C.k := by have := C.eM₂_add_two_le; have := C.eM_le_mT; have := hF.le_eM₂; omega
  have heMM : K.eM₁ ≤ eMc := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) K.R₂_pos hF.mul_le
  set W' : D'.Support K.eM₁ heM₁ K.R₂ := minimalSeqSupport
    ((isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) (hg := hg)
    (fun _ ↦ (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) (pow_pos C.L_pos _) hF.mul_le with hW'
  have hΩ'e : ∀ i, n < i → D'.Ω i = ∅ := fun i hi => minimalΩ_of_lt hi
  have h₁D : ∀ i, D'.Ω i ⊆ (cubeSeq C eMc K.M₁ heMc n hk.le c).Ω i := fun i => by
    rcases le_or_gt i n with hi | hi
    · rw [cubeSeq, minimalSeq_Ω_of_le hi, minimalSeq_Ω_of_le hi]; exact minimalDomain_mono hY4 i
    · rw [hΩ'e i hi]; exact Finset.empty_subset _
  have h₂D : ∀ i, D'.Ω i ⊆ (cubeSeq C eMc K.M₁ heMc (n + 1) hk c').Ω i := fun i => by
    rcases le_or_gt i n with hi | hi
    · rw [cubeSeq, minimalSeq_Ω_of_le hi, minimalSeq_Ω_of_le (hi.trans n.le_succ)]; exact minimalDomain_mono hY4' i
    · rw [hΩ'e i hi]; exact Finset.empty_subset _
  set A := cubeSupport C n hk.le c 1 with hAdef
  have hAY : A ⊆ Y := cubeSupport_mono C n hk.le c one_le_two
  have hdist : DistGE ((C.M₂ * C.R n - 20 * C.M₂) * C.L ^ n) (D'.Ω n)ᶜ A := by
    rw [hD', minimalSeq_Ω_of_le le_rfl]; exact hF.distGE_minimalDomain heMc (by omega : 20 ≤ C.R n) c 1
  have hM₂ : 1 ≤ C.M₂ := pow_pos C.L_pos _
  have h40 : 40 * C.M₂ ≤ C.M₂ * C.R n := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hRn
  have hhalf : (C.M₂ * C.R n : ℝ) / 2 ≤ ((C.M₂ * C.R n - 20 * C.M₂ : ℕ) : ℝ) := by
    have h1 : C.M₂ * C.R n ≤ 2 * (C.M₂ * C.R n - 20 * C.M₂) := by omega
    have h2 : ((C.M₂ * C.R n : ℕ) : ℝ) ≤ 2 * ((C.M₂ * C.R n - 20 * C.M₂ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul] at h2
    linarith only [h2]
  have hAΩ : A ⊆ D'.Ω n := fun x hx => hdist.mem_of_dinf_le (Nat.mul_pos (by omega) (pow_pos C.L_pos _)) hx (by rw [dinf_self]; exact Nat.zero_le _)
  -- the differences of the averages
  have hCB : 0 ≤ Cs * (K.B₃ * b) := by positivity
  have hself₂ : ∀ b' ∈ C.bondsWithin n hk.le Y, ‖((V b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr n hk.le F₂ b'.1 b'.2 : GLN)‖ ≤ C₃ * t := fun b' hb' =>
    have h1 := Scales.mem_bondsWithin.1 hb'
    hcl b' (Scales.mem_bondsWithin.2 ⟨hYY h1.1, hYY h1.2⟩)
  have hYn := isUnion_cubeSupport C n hk.le c 2
  have hdiff : ∀ i (hi : i ≤ n) (b' : Fin 4 × Site (C.cellNum i)), b' ∈ C.bondsWithin i (hi.trans hk.le) Y →
      ‖((fieldAverage C.toScales hr i (hi.trans hk.le) F₁ b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)‖ ≤ T * (b + t) := by
    intro i hi b' hb'
    have h0 := Scales.mem_bondsWithin.1 hb'
    have hdvd := C.cells_side_dvd_cells (hi.trans hk.le) hk.le hi
    have h1 := hL₁ hb₃ i hi b' hb'
    have h2 := hL₂ hb₃ i (hi.trans n.le_succ) b' (Scales.mem_bondsWithin.2 ⟨hYY h0.1, hYY h0.2⟩)
    have h3 := norm_cubeData_sub_le (hr := hr) hk V V' hi b'.1 b'.2 (s := C₃ * t + Cs * (K.B₃ * b)) (by positivity) fun hpar => by
      have hp1 : (C.cells n hk.le).centre (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) ∈ Y := by
        have e := cubeOf_centre_eq_parent hdvd b'.2
        have h4 := (hYn.mem_iff_centre _).1 h0.1
        rwa [e] at h4
      have hp2 : (C.cells n hk.le).centre ((parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2 : Site (C.cellNum n)) + unit _ b'.1) ∈ Y := by
        exact Eq.mp (congrArg (· ∈ Y) (congrArg (C.cells n hk.le).centre ((cubeOf_centre_eq_parent hdvd (b'.2 + unit (C.cellNum i) b'.1 : Site (C.cellNum i))).trans hpar)))
          ((hYn.mem_iff_centre _).1 h0.2)
      have h4 := hself₂ (b'.1, parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) (Scales.mem_bondsWithin.2 ⟨hp1, hp2⟩)
      have h5 := hL₂ hb₃ n n.le_succ (b'.1, parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) (Scales.mem_bondsWithin.2 ⟨hYY hp1, hYY hp2⟩)
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h4 h5)
    have h6 := norm_sub_le_norm_sub_add_norm_sub ((fieldAverage C.toScales hr i (hi.trans hk.le) F₁ b'.1 b'.2 : GLN) : Mat) (cubeData C hr n hk.le V i b'.1 b'.2 : GLN)
      (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)
    have h7 := norm_sub_le_norm_sub_add_norm_sub ((cubeData C hr n hk.le V i b'.1 b'.2 : GLN) : Mat) (cubeData C hr (n + 1) hk V' i b'.1 b'.2 : GLN)
      (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)
    rw [norm_sub_rev] at h2
    have h8 : T * (b + t) = C₃ * t + 3 * (Cs * (K.B₃ * b)) + (C₃ * b + 3 * (Cs * (K.B₃ * t))) := by rw [hTdef]; ring
    have h9 : 0 ≤ C₃ * b + 3 * (Cs * (K.B₃ * t)) := by positivity
    linarith only [h1, h2, h3, h6, h7, h8, h9]
  have hβ₁₂ : C₃ * t ≤ T * (b + t) := by
    have h8 : T * (b + t) = C₃ * t + (T * b + 3 * Cs * K.B₃ * t) := by rw [hTdef]; ring
    have h9 : 0 ≤ T * b + 3 * Cs * K.B₃ * t := by positivity
    linarith only [h8, h9]
  set d : ℝ := (C.M₂ * C.R n : ℝ) / 2 - 2 with hd
  have hd0 : 0 ≤ d := by
    have h1 : 40 ≤ C.M₂ * C.R n := (Nat.mul_le_mul_left 40 hM₂).trans h40
    have h2 : (40 : ℝ) ≤ C.M₂ * C.R n := by exact_mod_cast h1
    rw [hd]; linarith only [h2]
  have key := (H₅ _ _ D' hD₁ hD₂ hF' h₁D h₂D
    (cubeSeqSupport C (heMc := heMc) (hj := hk.le) (c := c) (heM₁ := heM₁) K.R₂_pos hF.mul_le hF.le_eM₂)
    (cubeSeqSupport C (heMc := heMc) (hj := hk) (c := c') (heM₁ := heM₁) K.R₂_pos hF.mul_le hF.le_eM₂) W' hY4 hY4'
    (hreg₁.mono hb₂) (hreg₂.mono hb₂) (F₁ := F₁) (F₂ := F₂) rfl rfl (A := A) hAY (J := n) (hΩ'e _ n.lt_succ_self) hd0 (mul_nonneg hC₃0.le ht) hβ₁₂
    (by have : T * (b + t) = (b * (2 * T) + t * (2 * T)) / 2 := by ring
        linarith only [this, hbT, htT]) (fun i hi b' hb' h1 h2 => by
      obtain ⟨hor, hn1, -⟩ := D'.mem_layerBonds.1 hb'
      have hin : i ≤ n := by
        by_contra hin
        rw [hΩ'e i (by omega)] at hor
        exact hor.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
      have hbW : b' ∈ C.bondsWithin i hi Y := Scales.mem_bondsWithin.2 ⟨h1, h2⟩
      refine ⟨hdiff i hin b' hbW, ?_⟩
      rcases hin.eq_or_lt with rfl | hlt
      · left
        rw [hA₁ b' hbW]
        exact hself₂ b' hbW
      · right
        intro w hw
        have h3 := hdist _ (Finset.mem_compl.2 fun h => hn1 (D'.Ω_anti (Nat.succ_le_of_lt hlt) h)) w hw
        have h4 : (C.M₂ * C.R n - 20 * C.M₂) * C.L ^ n ≤ dinf w ((C.cells i hi).centre b'.2) := by rw [dinf_comm]; exact h3.trans (Nat.sub_le _ _)
        have h5 : (((C.M₂ * C.R n - 20 * C.M₂ : ℕ) : ℝ)) * (C.L : ℝ) ^ n ≤ dinf w ((C.cells i hi).centre b'.2) := by exact_mod_cast h4
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)) h5
        rw [hd]; linarith only [hhalf])).2
  -- the test
  obtain ⟨-, hPU⟩ := (hK.cubeTest_le_iff hF c' ha).1 hT.test
  have hexp : Real.exp (-δ * d) = Real.exp (2 * δ) * Real.exp (-(δ / 2) * (C.M₂ * C.R n)) := by rw [← Real.exp_add, hd]; congr 1; ring
  have hE := Real.exp_pos (-(δ / 2) * (C.M₂ * C.R n))
  have hE2 := Real.exp_pos (2 * δ)
  refine (hK.cubeTest_le_iff hF c (by positivity)).2 ⟨hreg₁.mono hb₄, fun x μ ν hx => ?_⟩
  have h1 := key μ ν x n hk.le (Finset.subset_inter hx (hx.trans hAΩ))
  have h2 := hPU x μ ν (hx.trans (cubeSupport_subset_cubeSupport_succ hcc 1))
  have hL0 : (0 : ℝ) < (C.L : ℝ) ^ 2 := pow_pos (by exact_mod_cast C.L_pos) 2
  have h3 : a * (C.spacing 0 / C.spacing (n + 1)) ^ 2 = a / (C.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing n) ^ 2 := by
    rw [← C.spacing_zero_div_succ_sq_mul n, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hL0.ne']
  have h4 : C₂ * (C₃ * t + Real.exp (-δ * d) * (T * (b + t))) ≤ C₂ * (C₃ + 2 * T * Real.exp (2 * δ)) * (t + Real.exp (-(δ / 2) * (C.M₂ * C.R n)) * (b + t)) := by
    rw [hexp, mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    have h5 : 0 ≤ C₃ * (Real.exp (-(δ / 2) * (C.M₂ * C.R n)) * (b + t)) + 2 * T * Real.exp (2 * δ) * t + T * Real.exp (2 * δ) * (Real.exp (-(δ / 2) * (C.M₂ * C.R n)) * (b + t)) := by positivity
    linarith only [h5]
  have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (C.spacing 0 / C.spacing n))
  have h7 : (plaqDev F₁ (x, μ, ν) : ℝ) - plaqDev F₂ (x, μ, ν) ≤ C₂ * (C₃ * t + Real.exp (-δ * d) * (T * (b + t))) * (C.spacing 0 / C.spacing n) ^ 2 := (le_abs_self _).trans h1
  rw [h3] at h2
  linarith only [h2, h6, h7]

end MinimiserConstants

end WilsonLoop

end CoreLean

end
