module

public import CoreLean.LACellPre
public import CoreLean.LAConsMapK12
public import CoreLean.GridDG38A
public import CoreLean.LAStepSum
public import CoreLean.LAStepGrid

@[expose] public section

/-! # The geometry of the grid maps of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps (l. 11620). For the bundled setting `StepGrid.W` of a grid map
of `Z` onto `Z'`, and domains `Y`, `Y'` with `Y^∼ ⊂ Z`, `Y'^∼ ⊂ Z'` and `τ(Y) = Y'`:
* `image_cells` : the cells of `Y'` are the images of the cells of `Y`;
* `region` : the cells of `Y` satisfy the conditions of `YRegion`; the condition within `3Ma_n` of the centres follows from
  the one within `2Ma_n` of `Z`, as `Y^∼ ⊂ Z` (`margin_three`);
* `cells_near`, `bset_corr`, `cset_corr`, `lat_corr` : the centres of the cells, the bonds of `𝖻(𝒪)` and `𝖼(𝒪)`, and the
  coordinates on the grid of `π_{n+1}`;
* `sizesA` : the sizes of the tori. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge
  RetainedSmallField StepCubes GridMaps GridMaps.WGrid

section Seq

variable {S : SeqDom} {n : ℕ}

/-- **The torus is large against the cubes of `π_{n+1}`.** -/
theorem N0_large (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) (hj : n < S.k) :
    20 * S.L ^ (S.mM + n + 1) < SequenceAverages.N0 S := by
  have h1 : 1 ≤ S.L ^ (n + 1) := Nat.one_le_pow _ _ S.Lpos
  have h2 : S.L ^ (n + 1) ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hj
  rw [SequenceAverages.N0_eq, pow_add S.L S.mT, add_assoc, pow_add S.L S.mM]
  calc 20 * (S.L ^ S.mM * S.L ^ (n + 1)) = 2 * (10 * S.L ^ S.mM * S.L ^ (n + 1)) := by ring
    _ < 2 * (S.L ^ S.mT * S.L ^ (n + 1)) := by
        have := Nat.mul_lt_mul_of_pos_right hw h1; omega
    _ ≤ 2 * (S.L ^ S.mT * S.L ^ S.k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)

/-- A centre of a cell is the centre of a cell of a union of cells exactly when it lies in the union. -/
theorem mem_cellsOf (hmn : S.mM + n ≤ S.mT + S.k) {Y : Set (Tor (ellT S.L S.mT))}
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) S.mM n)) : c ∈ cellsOf S n hmn Y ↔ c ∈ Y := by
  have hself : c ∈ cell (piSide (S := S) S.mM n) c := by
    rw [mem_cell, sub_self, norm_zero]; exact (div_pos (piSide_pos _ _) two_pos).le
  refine ⟨fun h => (Finset.mem_filter.1 h).2 hself, fun h => ?_⟩
  rw [← cubesOf_cellsOf hmn hY] at h
  obtain ⟨c', hc', hcc⟩ := Set.mem_iUnion₂.1 h
  have hc'L := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).1
  have hx := latPt_spec S hc
  rw [cell_unique hmn hc hc'L (x := crd S 0 c) (by rw [hx]; exact hself) (by rw [hx]; exact hcc)]
  exact hc'

/-- **The condition within `3Ma_n` of the points of `Y`**, from the one within `2Ma_n` of `Z ⊃ Y^∼`: a point within `3s` of
`c ∈ Y` is within `2s` of a point within `s` of `c`. -/
theorem margin_three (hmn : S.mM + n ≤ S.mT + S.k) {Y Z : Set (Tor (ellT S.L S.mT))} (hZ : IsInner S n Z)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) (hYZ : tilde S (gridSide S (S.L ^ S.mM) n) Y ⊆ Z)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ cellsOf S n hmn Y) (y : Tor (ellT S.L S.mT)) (hy : ‖y - c‖ ≤ 3 * stepSide S n)
    (w : Tor (ellT S.L S.mT)) (hw : w ∉ S.Ω (n + 1)) : 10 * stepSide S n ≤ ‖y - w‖ := by
  have hs := gridSide_pos S S.mM n
  rw [← gridSide_eq_stepSide] at hy ⊢
  set s := gridSide S (S.L ^ S.mM) n with hsd
  have hlift : ∀ a : AddCircle (ellT S.L S.mT), ∃ t : ℝ, (t : AddCircle (ellT S.L S.mT)) = a ∧ |t| = ‖a‖ := fun a => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨u - round ((ellT S.L S.mT)⁻¹ * u) * ellT S.L S.mT, ?_, (AddCircle.norm_eq _).symm⟩
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  have hle : ∀ t : ℝ, ‖(t : AddCircle (ellT S.L S.mT))‖ ≤ |t| := fun t => WalkFamilies.norm_coe_le_abs _ t
  choose t ht htn using fun ν => hlift ((y - c) ν)
  have htb : ∀ ν, |t ν| ≤ 3 * s := fun ν => (htn ν).le.trans ((norm_le_pi_norm _ ν).trans hy)
  have hstep : ∀ r : ℝ, 0 ≤ r → ‖(fun ν => ((r * t ν : ℝ) : AddCircle (ellT S.L S.mT)))‖ ≤ r * (3 * s) := fun r hr => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (hle _).trans ?_
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (htb ν) hr
  set v : ℝ → Tor (ellT S.L S.mT) := fun r ν => ((r * t ν : ℝ) : AddCircle (ellT S.L S.mT)) with hv
  have hcL := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc).1
  have hcY : c + v (1 / 6) ∈ Y := (Finset.mem_filter.1 hc).2 (by
    rw [mem_cell, add_sub_cancel_left, ← GridMaps.gridSide_eq_piSide]
    exact (hstep (1 / 6) (by norm_num)).trans (le_of_eq (by rw [← hsd]; ring)))
  have hxZ : c + v (1 / 3) ∈ Z := hYZ (mem_tilde_of_near S (M := 2 * S.L ^ (S.mT + S.k - (S.mM + n))) hs
    (by have := S.Lpos; positivity) (by rw [hsd, GridMaps.gridSide_eq_piSide]; exact ellT_eq_piSide S hmn) hY hcY (by
      have e : c + v (1 / 3) - (c + v (1 / 6)) = v (1 / 6) := by
        funext ν
        simp only [hv, Pi.sub_apply, Pi.add_apply]
        rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
        congr 1; ring
      rw [dist_eq_norm, e]
      exact (hstep (1 / 6) (by norm_num)).trans_lt (by linarith only [hs])))
  refine hZ.margin _ hxZ y ?_ w hw
  have e : y - (c + v (1 / 3)) = v (2 / 3) := by
    funext ν
    have h1 : y ν - c ν = ((t ν : ℝ) : AddCircle (ellT S.L S.mT)) := (ht ν).symm
    simp only [hv, Pi.sub_apply, Pi.add_apply]
    rw [← sub_sub, h1, ← AddCircle.coe_sub]
    congr 1; ring
  rw [e]
  exact (hstep (2 / 3) (by norm_num)).trans (le_of_eq (by ring))

/-- The side of the cubes is less than half the side of the torus. -/
theorem stepSide_half (h28 : 28 ≤ S.L) (hj : n < S.k) : stepSide S n < ellT S.L S.mT / 2 := by
  have hs := stepSide_pos S n
  have hmn : S.mM + n ≤ S.mT + S.k := by have := S.mM_le; omega
  have h := ellT_eq_gridSide S hmn
  rw [gridSide_eq_stepSide] at h
  have h1 : 28 ≤ S.L ^ (S.mT + S.k - (S.mM + n)) := h28.trans (Nat.le_self_pow (by have := S.mM_le; omega) _)
  have h2 : ((56 : ℕ) : ℝ) ≤ ((2 * S.L ^ (S.mT + S.k - (S.mM + n)) : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 hs.le
  rw [h]
  push_cast at h3 ⊢
  linarith only [h3, hs]

end Seq

/-- **The sizes of the two tori** against the cubes of the minimal sequences, for a bundled setting. -/
theorem _root_.CoreLean.GridMaps.WGrid.sizesA (G : WGrid) (hw : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hw' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hMS : G.S'.mM = G.S.mM) (hL28 : 28 ≤ G.S.L) (h2 : 2 ≤ G.S.mM) {mc m₁ : ℕ}
    (hmc : 2 * (27 + G.S.L) * G.S.L ^ mc ≤ G.S.L ^ G.S.mM) (hm₁ : m₁ ≤ mc) : GridSizesA G G.S.mM mc (G.n + 1) m₁ := by
  have hLp := G.S.Lpos
  have hN := N0_large hw G.hn
  have hN' := N0_large hw' G.hn'
  rw [G.hL, hMS] at hN'
  have hh : G.S.L = 2 * hS G.S + 1 := SequenceAverages.L_eq G.S
  have hmcM : mc ≤ G.S.mM := by
    refine (Nat.pow_le_pow_iff_right (by omega : 1 < G.S.L)).1 (le_trans ?_ hmc)
    exact Nat.le_mul_of_pos_left _ (by omega)
  -- everything against `X = L^{G.n+1}` and `XL^{m_M}`
  set X := G.S.L ^ (G.n + 1) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hLp
  have hX28 : 28 ≤ X := hL28.trans (Nat.le_self_pow (Nat.succ_ne_zero G.n) _)
  set T := G.S.L ^ (G.S.mM + G.n + 1) with hT
  have hTX : T = G.S.L ^ G.S.mM * X := by rw [hT, hX, ← pow_add, add_assoc]
  have hLX : G.S.L * X ≤ T := by
    rw [hTX]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have h28T : 28 * X ≤ T := (Nat.mul_le_mul_right _ hL28).trans hLX
  have hn2 : 28 * G.S.L ^ (G.n + 1 + 1) ≤ T := by
    rw [hT]
    calc 28 * G.S.L ^ (G.n + 1 + 1) ≤ G.S.L * G.S.L ^ (G.n + 1 + 1) := Nat.mul_le_mul_right _ hL28
      _ = G.S.L ^ (G.n + 1 + 1 + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hLp (by omega)
  have hPn : G.S.L ^ (G.S.mM + (G.n + 1 - 1)) ≤ T := by rw [hT]; exact Nat.pow_le_pow_right hLp (by omega)
  have hmcX : 110 * G.S.L ^ (mc + (G.n + 1)) ≤ T := by
    rw [hTX, pow_add G.S.L mc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by omega)).trans hmc)
  have hm₁X : G.S.L ^ m₁ ≤ G.S.L ^ (mc + (G.n + 1)) := Nat.pow_le_pow_right hLp (by omega)
  have hrad : ∀ i ≤ G.n + 1, ∀ R, R + 7 * hS G.S + 2 ≤ 4 * G.S.L → 2 * (radL (hS G.S) i R + 1) ≤ 9 * T := by
    intro i hi R hR
    have h1 := radL_le (hS G.S) (by omega) i R
    rw [← hh] at h1
    have h3 : G.S.L ^ i * (R + 7 * hS G.S + 2) ≤ X * (4 * G.S.L) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hLp hi) hR
    have h4 : X * (4 * G.S.L) = 4 * (G.S.L * X) := by ring
    omega
  have hrad' : ∀ i < G.n + 1, 2 * (radL (hS G.S) i (4 * hS G.S + 1) + 1) ≤ 13 * T := by
    intro i hi
    have h1 := radL_le (hS G.S) (by omega) i (4 * hS G.S + 1)
    rw [← hh] at h1
    have h3 : G.S.L ^ i * (4 * hS G.S + 1 + 7 * hS G.S + 2) ≤ X * (6 * G.S.L) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hLp hi.le) (by omega)
    have h4 : X * (6 * G.S.L) = 6 * (G.S.L * X) := by ring
    omega
  have hkS := G.hk
  have hn := G.hn
  have hn' := G.hn'
  have hle := G.S.mM_le
  have hle' := G.S'.mM_le
  exact
    { hab := by change G.S.mM + (G.n + 1 - 1) ≤ G.S.mT + G.S.k; omega
      hab' := by change G.S.mM + (G.n + 1 - 1) ≤ G.S'.mT + G.S'.k; omega
      hL5 := by change 5 * G.S.L ^ (G.S.mM + (G.n + 1 - 1)) < SequenceAverages.N0 G.S; omega
      hL5' := by change 5 * G.S.L ^ (G.S.mM + (G.n + 1 - 1)) < SequenceAverages.N0 G.S'; omega
      hm0 := by change mc + (G.n + 1) ≤ G.S.mT + G.S.k; omega
      hm0' := by change mc + (G.n + 1) ≤ G.S'.mT + G.S'.k; omega
      hszD := by
        change 2 * (G.S.L ^ (mc + (G.n + 1)) + 27 * G.S.L ^ (mc + (G.n + 1)) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.S; omega
      hszD' := by
        change 2 * (G.S.L ^ (mc + (G.n + 1)) + 27 * G.S.L ^ (mc + (G.n + 1)) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.S'; omega
      hsm := by change 2 * X < SequenceAverages.N0 G.S; omega
      hsm' := by change 2 * X < SequenceAverages.N0 G.S'; omega
      hsz := by change 24 * G.S.L ^ (G.n + 1 + 1) < SequenceAverages.N0 G.S; omega
      hsz' := by change 24 * G.S.L ^ (G.n + 1 + 1) < SequenceAverages.N0 G.S'; omega
      hrad := fun i hi => ⟨(hrad i hi 0 (by omega)).trans_lt (by change _ < SequenceAverages.N0 G.S; omega),
        (hrad i hi 0 (by omega)).trans_lt (by change _ < SequenceAverages.N0 G.S'; omega)⟩
      hrad3 := fun i hi => ⟨(hrad i hi 3 (by omega)).trans_lt (by change _ < SequenceAverages.N0 G.S; omega),
        (hrad i hi 3 (by omega)).trans_lt (by change _ < SequenceAverages.N0 G.S'; omega)⟩
      hr := fun i hi => ⟨(hrad' i hi).trans_lt (by change _ < SequenceAverages.N0 G.S; omega),
        (hrad' i hi).trans_lt (by change _ < SequenceAverages.N0 G.S'; omega)⟩
      hN := by change 2 * 5 < SequenceAverages.N0 G.S; omega
      hN' := by change 2 * 5 < SequenceAverages.N0 G.S'; omega }

namespace StepGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}
  (D : StepGrid 𝒢 𝒢' O O' Z Z')

include D

lemma M5 : 5 ≤ 𝒢.S.L ^ 𝒢.S.mM := by
  have hL : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact D.L_ge
  have h1 : 1 ≤ 𝒢.S.L ^ mw := Nat.one_le_pow _ _ 𝒢.S.Lpos
  have h2 : 20 * 1 * 1 ≤ (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1
  have := D.RWM
  omega

omit D in
lemma pow_dvd_N0 (S : SeqDom) {n : ℕ} (hj : n < S.k) {m : ℕ} (hm : m ≤ S.mM + n + 1) :
    S.L ^ m ∣ SequenceAverages.N0 S := by
  rw [SequenceAverages.N0_eq]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := S.mM_le; omega)) _

/-- The vector of the grid map is a multiple of the side of the cubes of `π_n`. -/
lemma vdvd : D.W.τ.isId = false → ∀ μ, ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ) ∣ D.W.τ.v μ := fun h μ =>
  (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (Nat.le_succ _))).trans (D.τ.v_dvd h μ)

/-- **The centres of the cells of the sites of `X̂` lie in `X̂`.** -/
theorem cells_near (hZ : 𝒢.ZCond Z) : ∀ x ∈ D.W.X, ∀ c ∈ Lat (ellT D.W.T.L D.W.T.mT) (piSide (S := D.W.T) D.W.S.mM D.W.n),
    D.W.T.ef x ∈ cell (piSide (S := D.W.T) D.W.S.mM D.W.n) c → crd D.W.T 0 c ∈ D.W.X := fun _ hx _ hc hxc =>
  nearZ_centre (S := 𝒢.S) D.M5 hj hZ.2.2.cubes hx hc hxc

/-- **The bonds of `𝖻(𝒪)` correspond**: a bond with its first end in `X̂` and its image lie in `𝖻(𝒪)`, `𝖻(𝒪')`. -/
theorem bset_corr (μ : Fin 4) (z : Site (nn (hS D.W.T) D.W.T.mT D.W.T.k D.W.n))
    (hz : upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ D.W.X) :
    (((μ, z) : Fin 4 × FineL (hS D.W.S) D.W.S.mT D.W.S.k D.W.n) ∈ O.σ.bset ↔
      ((D.τ.σ μ, D.W.τn z) : Fin 4 × FineL (hS D.W.S') D.W.S'.mT D.W.S'.k D.W.n) ∈ O'.σ.bset) := by
  have h1 : levelPoint 𝒢.S n z ∈ stepO 𝒢.S n := Set.mem_of_eq_of_mem (levelPoint_eq_ef 𝒢.S hj.le z) (D.sub _ hz)
  exact iff_of_true ((O.σ_b _).2 (Or.inl h1)) ((O'.σ_b _).2 (Or.inl ((D.W.stepO_corr hz).2 h1)))

/-- **The bonds of `𝖼(𝒪)` correspond.** -/
theorem cset_corr (μ : Fin 4) (y : Site (nn (hS D.W.T) D.W.T.mT D.W.T.k (D.W.n + 1)))
    (y' : Site (nn (hS D.W.T') D.W.T'.mT D.W.T'.k (D.W.n + 1)))
    (hz : upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n (up (hS D.W.T) D.W.T.mT D.W.T.k D.W.n y) ∈ D.W.X)
    (hy : up (hS D.W.T') D.W.T'.mT D.W.T'.k D.W.n y' = D.W.τn (up (hS D.W.T) D.W.T.mT D.W.T.k D.W.n y)) :
    (((μ, y) : Fin 4 × CoarseL (hS D.W.S) D.W.S.mT D.W.S.k D.W.n) ∈ O.σ.cset ↔
      ((D.τ.σ μ, y') : Fin 4 × CoarseL (hS D.W.S') D.W.S'.mT D.W.S'.k D.W.n) ∈ O'.σ.cset) := by
  have h1 : levelPoint 𝒢.S n (up (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y) ∈ stepO 𝒢.S n :=
    Set.mem_of_eq_of_mem (levelPoint_eq_ef 𝒢.S hj.le _) (D.sub _ hz)
  have h2 : levelPoint 𝒢'.S n (up (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y') ∈ stepO 𝒢'.S n :=
    Set.mem_of_eq_of_mem (congrArg (levelPoint 𝒢'.S n) hy) ((D.W.stepO_corr hz).2 h1)
  exact iff_of_true ((O.σ_c _).2 (Or.inl (Set.mem_of_eq_of_mem (levelPoint_up 𝒢.S hj y).symm h1)))
    ((O'.σ_c _).2 (Or.inl (Set.mem_of_eq_of_mem (levelPoint_up 𝒢'.S hj' y').symm h2)))

/-- **The coordinates on the grid of `π_{n+1}` correspond.** -/
theorem lat_corr (y : Site (SequenceAverages.N0 D.W.T)) (hy : y ∈ D.W.X)
    (h : ∀ μ, boxWidth D.W.S (D.W.n + 1) ∣ (D.W.τ.map y μ).val) (μ : Fin 4) :
    boxWidth D.W.S (D.W.n + 1) ∣ (y μ).val := by
  have e : boxWidth 𝒢.S (n + 1) = 𝒢.S.L ^ (𝒢.S.mM + n + 1) := by unfold boxWidth; rw [← pow_add, add_assoc]
  have h1 := h (D.τ.σ μ)
  change boxWidth 𝒢.S (n + 1) ∣ _ at h1 ⊢
  rw [e] at h1 ⊢
  have hN' : 𝒢.S.L ^ (𝒢.S.mM + n + 1) ∣ SequenceAverages.N0 𝒢'.S := by
    rw [← L_same 𝒢 𝒢', ← mM_same 𝒢 𝒢']; exact pow_dvd_N0 𝒢'.S hj' le_rfl
  have hm := D.τ.val_modEq dvd_rfl (pow_dvd_N0 𝒢.S hj le_rfl) hN' hy μ
  exact Int.natCast_dvd_natCast.1 ((Int.ModEq.dvd_iff hm).1 (Int.natCast_dvd_natCast.2 h1))

variable {Y : Set 𝒢.Tr} {Y' : Set 𝒢'.Tr}

/-- The boxes about the centres of the cells of `Y` lie in `X̂`. -/
theorem cells_deep (hY : 𝒢.YIn Y Z) (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k) {c : 𝒢.Tr} (hc : c ∈ cellsOf 𝒢.S n hmn Y)
    {w : Fin 4 → ℤ} (hw : ∀ ν, |w ν| ≤ 13 * ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ)) : ofs (crd 𝒢.S 0 c) w ∈ nearZ 𝒢.S n Z :=
  nearZ_deep D.M5 hj hY.1.isCubeUnion hY.2 ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc).1)
    (Finset.mem_filter.1 hc).2 hw

theorem cells_centre (hY : 𝒢.YIn Y Z) (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k) {c : 𝒢.Tr} (hc : c ∈ cellsOf 𝒢.S n hmn Y) :
    crd 𝒢.S 0 c ∈ nearZ 𝒢.S n Z := by
  have h := D.cells_deep hY hmn hc (w := 0) fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
  rwa [GridMaps.ofs_zero] at h

/-- **The cells of `Y'` are the images of the cells of `Y`.** -/
theorem image_cells (hY : 𝒢.YIn Y Z) (hY' : 𝒢'.YIn Y' Z') (hYY : MapsOnto 𝒢 𝒢' D.τ Y Y')
    (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k) (hmn' : 𝒢'.S.mM + n ≤ 𝒢'.S.mT + 𝒢'.S.k) :
    (cellsOf 𝒢.S n hmn Y).image D.W.cellMap = cellsOf 𝒢'.S n hmn' Y' := by
  have hM := mM_same 𝒢 𝒢'
  have hN : 𝒢.S.L ^ (𝒢.S.mM + n) ∣ SequenceAverages.N0 𝒢.S := pow_dvd_N0 𝒢.S hj (Nat.le_succ _)
  have hN' : 𝒢.S.L ^ (𝒢.S.mM + n) ∣ SequenceAverages.N0 𝒢'.S := by
    rw [← L_same 𝒢 𝒢', ← mM_same 𝒢 𝒢']; exact pow_dvd_N0 𝒢'.S hj' (Nat.le_succ _)
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  ext c'
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    have hcL := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc).1
    have hcX := D.cells_centre hY hmn hc
    have hL := D.W.cellMap_lat D.vdvd hN hN' hcL hcX
    refine (mem_cellsOf hmn' hY'.1.isCubeUnion (by rw [hM]; exact hL)).2 ?_
    have hcY : crd 𝒢.S 0 c ∈ fineSet 𝒢.S Y := by
      show 𝒢.S.ef (crd 𝒢.S 0 c) ∈ Y
      rw [latPt_spec 𝒢.S hcL]; exact (mem_cellsOf hmn hY.1.isCubeUnion hcL).1 hc
    have h : D.τ.map (crd 𝒢.S 0 c) ∈ fineSet 𝒢'.S Y' := hYY ▸ Set.mem_image_of_mem _ hcY
    exact h
  · intro hc'
    have hc'L := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc').1
    have h : crd 𝒢'.S 0 c' ∈ fineSet 𝒢'.S Y' := by
      show 𝒢'.S.ef (crd 𝒢'.S 0 c') ∈ Y'
      rw [latPt_spec 𝒢'.S hc'L]; exact (mem_cellsOf hmn' hY'.1.isCubeUnion hc'L).1 hc'
    rw [← hYY] at h
    obtain ⟨x, hx, hxc⟩ := h
    have hxX : x ∈ D.W.X := sub_nearZ 𝒢.S n Z (hYZ hx)
    have h0 : ∀ N₀ : ℕ, 0 < N₀ → ∀ i, 2 * |(0 : Fin 4 → ℤ) i| < (N₀ : ℤ) := fun N₀ hN₀ i => by
      rw [Pi.zero_apply, abs_zero, mul_zero]; exact_mod_cast hN₀
    have e0 : ofs (n := SequenceAverages.N0 D.W.T) x 0 = x := GridMaps.ofs_zero _
    obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre (G := D.W) (a := 𝒢.S.mM) (b := n) hmn (by rw [← hM]; exact hmn') D.vdvd hxX
      (w := 0) (h0 _ (NeZero.pos _)) (h0 _ (NeZero.pos _)) (Set.mem_of_eq_of_mem e0 hxX)
      (by rw [← hM]; exact hc'L) (hxc.symm.trans (GridMaps.ofs_zero _).symm)
    refine Finset.mem_image.2 ⟨c, (mem_cellsOf hmn hY.1.isCubeUnion hcL).2 ?_, hcm⟩
    replace hcc := hcc.trans e0
    have e : 𝒢.S.ef (crd 𝒢.S 0 c) = c := latPt_spec 𝒢.S hcL
    have hx' : 𝒢.S.ef x ∈ Y := hx
    rw [← e]
    exact (congrArg (fun x => 𝒢.S.ef x ∈ Y) hcc).mpr hx'

/-- **The cells of `Y` satisfy the conditions of `YRegion`.** -/
theorem region (hZ : 𝒢.ZCond Z) (hZ' : 𝒢'.ZCond Z') (hY : 𝒢.YIn Y Z) (hY' : 𝒢'.YIn Y' Z')
    (hYY : MapsOnto 𝒢 𝒢' D.τ Y Y') (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k) (hmn' : 𝒢'.S.mM + n ≤ 𝒢'.S.mT + 𝒢'.S.k) :
    YRegion D.W (cellsOf 𝒢.S n hmn Y) where
  lat := fun c hc => (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc).1
  deep := fun c hc w hw => D.cells_deep hY hmn hc hw
  marg := fun c hc => margin_three hmn hZ.2.2 hY.1.isCubeUnion hY.2 hc
  marg' := fun c hc => margin_three hmn' hZ'.2.2 hY'.1.isCubeUnion hY'.2
    (D.image_cells hY hY' hYY hmn hmn' ▸ Finset.mem_image_of_mem _ hc)
  half := stepSide_half (by rw [𝒢.L_eq]; exact D.L_ge) hj
  half' := by
    have h := stepSide_half (S := 𝒢'.S) (n := n) (by rw [𝒢'.L_eq]; exact D.L_ge) hj'
    have e : stepSide 𝒢'.S n = stepSide 𝒢.S n := by
      unfold stepSide; rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢', k_same 𝒢 𝒢']
    rw [e] at h
    exact h

/-- **The sizes of the two tori** against the cubes of the minimal sequences. -/
theorem sizesA (h2 : 2 ≤ 𝒢.S.mM) {mc m₁ : ℕ} (hmc : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ mc ≤ 𝒢.S.L ^ 𝒢.S.mM) (hm₁ : m₁ ≤ mc) :
    GridSizesA D.W 𝒢.S.mM mc (n + 1) m₁ :=
  D.W.sizesA 𝒢.wide 𝒢'.wide (mM_same 𝒢 𝒢') (by show 28 ≤ 𝒢.S.L; rw [𝒢.L_eq]; exact D.L_ge) h2 hmc hm₁

end StepGrid
end RetainedUnit
end CoreLean
