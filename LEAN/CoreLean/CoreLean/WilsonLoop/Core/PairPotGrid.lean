module

public import CoreLean.LAStepGridSizes
public import CoreLean.WilsonLoop.Core.CreatedInvariance
public import CoreLean.WilsonLoop.Core.CubesGrid

@[expose] public section

/-!
# The potentials at pairs under a grid map

Core (`BALABAN_CORE.tex`), `prop:r-potentials-pairs`(iv): for two settings with a grid map which carries the terms with `X̂ ⊆ Y` onto the terms
of the second setting with centres in `τ(Y)`, with `f'_{(j,τ(X))}(τ_*q') = f_{(j,X)}(q')`, the potentials `𝐕_𝐑(Y; q, A)` and
`𝐕'_𝐑(τ(Y); τ_*q, τ_*A)` agree.

* `StepGrid.pairPot_transport`: **(iv)**, for `layerPot` at the functions `pairFn`, whose sum over the terms is the potential of the
  proposition.
* `quadPair_map`, `pairMove_map`: the pair of a quadruple and the moved pairs are carried, the second entry being formed from the
  configuration on the plaquettes at the bond.
* `StepGrid.cauchyConstituent_pairFn`: the function of a constituent at corresponding forms.
* `StepGrid.StepCorr`, `StepGrid.exists_constituentMap`: the cubes of the step and the constituents.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths WalkLocal
  BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Pairs

variable (hG : G.LieInput)

variable {W : WGrid} {Zs : Set (Tor (ellT W.T.L W.T.mT))}

/-- **The pair of a quadruple** at the image of a site of `𝐞⁻¹Z`. -/
theorem quadPair_map (hZX : W.T.ef ⁻¹' Zs ⊆ W.X) {Φ : Quad W.T N} {Φ' : Quad W.T' N} (h : W.QBox4 Zs Φ Φ')
    {x : Site (SequenceAverages.N0 W.T)} (hx : x ∈ W.T.ef ⁻¹' Zs) (μ : Fin 4) :
    Φ'.J (W.τ.σ μ) (W.τ.map x) = Φ.J μ x := W.source_carried hZX h x hx μ

/-- **The moved pairs** at two sites `x`, `y` with configurations and forms which agree on the boxes of the radius 4 about them, up to a
permutation of the directions, and with second entries which agree at the sites. -/
theorem pairMove_map {S S' : SeqDom} (ha : aC S' = aC S) {σ : Equiv.Perm (Fin 4)}
    {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    {q' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')}
    {H : Form1 N (SequenceAverages.N0 S)} {H' : Form1 N (SequenceAverages.N0 S')} {x : Site (SequenceAverages.N0 S)}
    {y : Site (SequenceAverages.N0 S')} (hq : AgreeP σ q.1 q'.1 x y 4)
    (hH : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ∀ ν, H' (σ ν) (ofs y (w ∘ σ.symm)) = H ν (ofs x w)) (μ : Fin 4)
    (h2 : q'.2 (σ μ) y = q.2 μ x) :
    (pairMove hG q' (projF hG S' H')).1 (σ μ) y = (pairMove hG q (projF hG S H)).1 μ x ∧
      (pairMove hG q' (projF hG S' H')).2 (σ μ) y = (pairMove hG q (projF hG S H)).2 μ x := by
  have h1 : AgreeP σ (expMul (aC S) (projF hG S H) q.1) (expMul (aC S') (projF hG S' H') q'.1) x y 4 := fun w hw ν => by
    show expU ((Complex.I * aC S') • projF hG S' H' (σ ν) (ofs y (w ∘ σ.symm))) * q'.1 (σ ν) (ofs y (w ∘ σ.symm)) =
      expU ((Complex.I * aC S) • projF hG S H ν (ofs x w)) * q.1 ν (ofs x w)
    rw [ha, hq w hw ν, projF_apply, projF_apply, hH w hw ν]
  have h0 : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  have e0 := h1 0 (fun i => by simp) μ
  rw [h0, ofs_zero, ofs_zero] at e0
  refine ⟨e0, ?_⟩
  show movedSecond S' hG q'.1 q'.2 (projF hG S' H') 0 (σ μ) y = movedSecond S hG q.1 q.2 (projF hG S H) 0 μ x
  rw [movedSecond_zero, movedSecond_zero, h2, ha]
  rw [ha] at h1
  rw [current_agreeP hG (aC S) h1 μ, current_agreeP hG (aC S) hq μ]

/-- The transported form at the image of a site. -/
theorem transportF1L_map (H : Form1 N (SequenceAverages.N0 W.T)) {z : Site (SequenceAverages.N0 W.T)} (hz : z ∈ W.X) (μ : Fin 4) :
    W.transportF1L W.X H (W.τ.σ μ) (W.τ.map z) = H μ z :=
  (congrFun (W.τ.transportF1_apply W.X H μ) _).trans (W.τ.transportL_map_mem _ hz hz)

/-- The transported form vanishes off the image. -/
theorem transportF1L_off (H : Form1 N (SequenceAverages.N0 W.T)) {y : Site (SequenceAverages.N0 W.T')} (hy : ¬ ∃ z ∈ W.X, W.τ.map z = y) (μ : Fin 4) :
    W.transportF1L W.X H μ y = 0 :=
  W.τ.transportL_nmem _ fun ⟨z, hz, h⟩ => hy ⟨z, hz.1, h⟩

/-- The transport of a product. -/
theorem scaleForm_transportF1L {w : Site (SequenceAverages.N0 W.T) → ℂ} {w' : Site (SequenceAverages.N0 W.T') → ℂ}
    (hw : ∀ z ∈ W.X, w' (W.τ.map z) = w z) (H : Form1 N (SequenceAverages.N0 W.T)) :
    scaleForm w' (W.transportF1L W.X H) = W.transportF1L W.X (scaleForm w H) := by
  funext μ' y
  obtain ⟨μ, rfl⟩ := W.τ.σ.surjective μ'
  by_cases h : ∃ z ∈ W.X, W.τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := h
    show w' (W.τ.map z) • W.transportF1L W.X H (W.τ.σ μ) (W.τ.map z) = _
    rw [transportF1L_map _ hz, transportF1L_map _ hz, hw z hz]
    rfl
  · show w' y • W.transportF1L W.X H (W.τ.σ μ) y = _
    rw [transportF1L_off _ h, transportF1L_off _ h, smul_zero]

/-- The transport of a form with values in `𝔤^c`. -/
theorem transportF1L_mem_lieC (hG : G.LieInput) {H : Form1 N (SequenceAverages.N0 W.T)} (hH : ∀ ν x, H ν x ∈ G.lieC) (ν : Fin 4)
    (y : Site (SequenceAverages.N0 W.T')) : W.transportF1L W.X H ν y ∈ G.lieC := by
  obtain ⟨μ, rfl⟩ := W.τ.σ.surjective ν
  by_cases h : ∃ z ∈ W.X, W.τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := h
    rw [transportF1L_map _ hz]; exact hH μ z
  · rw [transportF1L_off _ h]; exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

/-- The transport commutes with the adjoint. -/
theorem transportF1L_star (H : Form1 N (SequenceAverages.N0 W.T)) :
    W.transportF1L W.X (fun ν x => (H ν x).conjTranspose) = fun ν y => (W.transportF1L W.X H ν y).conjTranspose := by
  funext ν y
  obtain ⟨μ, rfl⟩ := W.τ.σ.surjective ν
  by_cases h : ∃ z ∈ W.X, W.τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := h
    rw [transportF1L_map _ hz, transportF1L_map _ hz]
  · rw [transportF1L_off _ h, transportF1L_off _ h, Matrix.conjTranspose_zero]

end Pairs

/-- The constituent functions of two terms which take the same values near the segment. -/
theorem cauchyConstituent_congr_near {n n' : ℕ} [NeZero n] [NeZero n'] {Φ : Form1 N n → ℂ} {Φ' : Form1 N n' → ℂ} {ζ : Site n → ℝ}
    {ζ' : Site n' → ℝ} {H : Form1 N n} {H' : Form1 N n'} {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ τ : ℂ, ‖τ‖ < r →
      Φ' (scaleForm (fun x => (t : ℂ) + τ * ζ' x) H') = Φ (scaleForm (fun x => (t : ℂ) + τ * ζ x) H)) :
    cauchyConstituent Φ' ζ' H' = cauchyConstituent Φ ζ H := by
  unfold cauchyConstituent
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with τ hτ
  exact h t ht τ (mem_ball_zero_iff.1 hτ)

/-- Two cubes of the step with the same image are equal. -/
theorem imgIdx_inj {G : WGrid} (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    {k l : Fin 4 → Fin (StepCubes.stepQ G.S G.n)} {hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X} {hlX : crd G.T 0 (kPt G.S G.n l) ∈ G.X}
    (h : imgIdx hmM hvd hdN hdN' k hkX = imgIdx hmM hvd hdN hdN' l hlX) : k = l := by
  have hm : G.n ≤ G.S.k := by have := G.hjk; omega
  have hm' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have e := (kPt_imgIdx hmM hvd hdN hdN' hm' k hkX).symm.trans ((congrArg (kPt G.S' G.n) h).trans (kPt_imgIdx hmM hvd hdN hdN' hm' l hlX))
  exact stepIdx_unique G.S hm k l fun ν => congrFun (G.cellMap_injOnL (kPt_lat_pi k) (kPt_lat_pi l) hkX hlX e) ν

section Grid

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'
/-- **The function of a constituent under a grid map**: at a form `H` and its transport `τ_*H`, for functions `ζ`, `ζ'` which agree at the
corresponding sites, and for terms `f`, `f'` which take the same values at the pairs moved by `H₁` and by `τ_*H₁`, wherever the numbers of `H₁` in the first setting
and those of `τ_*H₁` in the second one are less than `t_*`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.cauchyConstituent_pairFn (D : StepGrid 𝒢 𝒢' O O' Z Z') {X₁ : Set 𝒢.Tr} {X₂ : Set 𝒢'.Tr}
    {Φ : Quad (TT) N} {Φ' : Quad (TT') N} {V : Config N (SequenceAverages.N0 𝒢.S)} (hV : ∀ μ x, V μ x ∈ G.carrier)
    {V' : Config N (SequenceAverages.N0 𝒢'.S)} (hV' : ∀ μ x, V' μ x ∈ G.carrier) (hβ1 : F.β ≤ 1) {η η' ts ts' c c' : ℝ} (hη : 0 < η) (hηs : η < ts)
    (hη' : 0 < η') (hηs' : η' < ts') (hc0 : 0 ≤ c) (hc0' : 0 ≤ c') {H : Form1 N (SequenceAverages.N0 𝒢.S)} {H' : Form1 N (SequenceAverages.N0 𝒢'.S)}
    (hHl : ∀ ν x, H ν x ∈ G.lieC) (hHb : FieldBounds 𝒢.S X₁ n V F.β η H) (hHb' : FieldBounds 𝒢'.S X₂ n V' F.β η' H')
    (hHH : H' = D.W.transportF1L D.W.X H)
    {ζ : Site (SequenceAverages.N0 𝒢.S) → ℝ} {ζ' : Site (SequenceAverages.N0 𝒢'.S) → ℝ} (hζ : ZetaBounds 𝒢.S X₁ n c ζ) (hζ' : ZetaBounds 𝒢'.S X₂ n c' ζ')
    (hζζ : ∀ z ∈ D.W.X, ζ' (D.τ.map z) = ζ z)
    {f : Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    {f' : Config N (SequenceAverages.N0 𝒢'.S) × Form1 N (SequenceAverages.N0 𝒢'.S) → ℂ}
    (hff : ∀ H₁ : Form1 N (SequenceAverages.N0 𝒢.S), (∀ ν x, H₁ ν x ∈ G.lieC) → ∀ h < ts, FieldBounds 𝒢.S X₁ n V F.β h H₁ →
      ∀ h' < ts', FieldBounds 𝒢'.S X₂ n V' F.β h' (D.W.transportF1L D.W.X H₁) →
        f' (pairMove hG (quadPair Φ') (D.W.transportF1L D.W.X H₁)) = f (pairMove hG (quadPair Φ) H₁)) :
    cauchyConstituent (pairFn hG (quadPair Φ') f') ζ' H' = cauchyConstituent (pairFn hG (quadPair Φ) f) ζ H := by
  have hr : 0 < (ts - η) / ((1 + 3 * c) * η) := div_pos (sub_pos.2 hηs) (by positivity)
  have hr' : 0 < (ts' - η') / ((1 + 3 * c') * η') := div_pos (sub_pos.2 hηs') (by positivity)
  refine cauchyConstituent_congr_near (lt_min hr hr') fun t ht τ hτ => ?_
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  obtain ⟨h, hh, hb⟩ := FieldFam.fieldBounds_scaleForm hj.le hV hβ1 hη hc0 hHb hζ ht1 (hτ.trans_le (min_le_left _ _))
  obtain ⟨h', hh', hb'⟩ := FieldFam.fieldBounds_scaleForm hj'.le hV' hβ1 hη' hc0' hHb' hζ' ht1 (hτ.trans_le (min_le_right _ _))
  have hl := FieldFam.scaleForm_mem hHl hG fun x => (t : ℂ) + τ * ζ x
  have e : scaleForm (fun x => (t : ℂ) + τ * ζ' x) H' = D.W.transportF1L D.W.X (scaleForm (fun x => (t : ℂ) + τ * ζ x) H) := by
    rw [hHH]
    exact scaleForm_transportF1L (W := D.W) (fun z hz => congrArg (fun a : ℝ => (t : ℂ) + τ * a) (hζζ z hz)) H
  rw [e] at hb' ⊢
  show f' (pairMove hG (quadPair Φ') (projF hG 𝒢'.S _)) = f (pairMove hG (quadPair Φ) (projF hG 𝒢.S _))
  rw [projF_of_mem hl]
  refine (congrArg (fun K => f' (pairMove hG (quadPair Φ') K)) (projF_of_mem (S := 𝒢'.S) (transportF1L_mem_lieC (W := D.W) hG hl))).trans ?_
  exact hff _ hl h hh hb h' hh' hb'

/-! ### The cubes of the step -/

/-- `22L^{m_M+n} < N₀`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.eleven_lt (S : SeqDom) (h0 : 28 ≤ S.L) (h1 : n < S.k) :
    2 * (11 * (S.L ^ (S.mM + n) : ℕ) : ℤ) < (SequenceAverages.N0 S : ℤ) := by
  have h2 : S.L * S.L ^ (S.mM + n) ≤ S.L ^ (S.mT + S.k) := by
    rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right S.Lpos (by have := S.mM_le; omega)
  have h3 : 28 * S.L ^ (S.mM + n) ≤ S.L * S.L ^ (S.mM + n) := Nat.mul_le_mul_right _ h0
  have h4 : 0 < S.L ^ (S.mM + n) := pow_pos S.Lpos _
  have h5 : 2 * (11 * S.L ^ (S.mM + n)) < SequenceAverages.N0 S := by rw [SequenceAverages.N0_eq]; omega
  exact_mod_cast h5

/-- **The cube `k'` of the step of the second setting is the image of the cube `k`**, the fine site of whose corner lies in `X̂`. -/
def _root_.CoreLean.RetainedUnit.StepGrid.StepCorr (D : StepGrid 𝒢 𝒢' O O' Z Z') (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n))
    (k' : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)) : Prop :=
  ∃ hkX : crd D.W.T 0 (kPt D.W.S D.W.n k) ∈ D.W.X, imgIdx (G := D.W) (m := D.W.n) (StepGrid.mM_same 𝒢 𝒢') D.vdvd D.dvd_N0 D.dvd_N0' k hkX = k'

theorem _root_.CoreLean.RetainedUnit.StepGrid.exists_stepCorr (D : StepGrid 𝒢 𝒢' O O' Z Z') {x : Site (SequenceAverages.N0 𝒢.S)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 2 * ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ)) → ofs x w ∈ D.W.X)
    {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)} (hk : StepCubes.stepZeta 𝒢.S n k x ≠ 0) : ∃ k', D.StepCorr k k' := by
  obtain ⟨w, hw, e⟩ := corner_fine_near 𝒢.S k (x := x) hk
  have hkX : crd D.W.T 0 (kPt D.W.S D.W.n k) ∈ D.W.X := e ▸ hdeep w hw
  exact ⟨_, hkX, rfl⟩

theorem _root_.CoreLean.RetainedUnit.StepGrid.exists_stepCorr' (D : StepGrid 𝒢 𝒢' O O' Z Z') {x : Site (SequenceAverages.N0 𝒢.S)}
    (hx : x ∈ D.W.X)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 2 * ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ)) → ofs x w ∈ D.W.X)
    {k' : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)} (hk : StepCubes.stepZeta 𝒢'.S n k' (D.τ.map x) ≠ 0) : ∃ k, D.StepCorr k k' := by
  have hL : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact D.L_ge
  have hL' : 28 ≤ 𝒢'.S.L := by rw [𝒢'.L_eq]; exact D.L_ge
  have hab : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
  have hab' : 𝒢.S.mM + n ≤ 𝒢'.S.mT + 𝒢'.S.k := by have := 𝒢'.S.mM_le; have := StepGrid.mM_same 𝒢 𝒢'; omega
  have hsm' : 2 * (11 * (𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ) < (SequenceAverages.N0 𝒢'.S : ℤ) := by
    rw [← StepGrid.L_same 𝒢 𝒢', ← StepGrid.mM_same 𝒢 𝒢']; exact StepGrid.eleven_lt 𝒢'.S hL' hj'
  exact exists_imgIdx_eq (G := D.W) (StepGrid.mM_same 𝒢 𝒢') D.vdvd D.dvd_N0 D.dvd_N0' hab hab' (StepGrid.eleven_lt 𝒢.S hL hj) hsm' hx hdeep k' hk

/-- The functions `ζ_□` of corresponding cubes. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.StepCorr.zeta {D : StepGrid 𝒢 𝒢' O O' Z Z'} {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)}
    {k' : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)} (h : D.StepCorr k k') {x : Site (SequenceAverages.N0 𝒢.S)} (hx : x ∈ D.W.X) :
    StepCubes.stepZeta 𝒢'.S n k' (D.τ.map x) = StepCubes.stepZeta 𝒢.S n k x := by
  obtain ⟨hkX, rfl⟩ := h
  have hL : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact D.L_ge
  have hL' : 28 ≤ 𝒢'.S.L := by rw [𝒢'.L_eq]; exact D.L_ge
  have hs : StepCubes.stepSide 𝒢'.S n = StepCubes.stepSide 𝒢.S n := by
    unfold StepCubes.stepSide
    rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢', show 𝒢'.S.k = 𝒢.S.k from D.W.hk]
  exact stepZeta_imgIdx (G := D.W) (StepGrid.mM_same 𝒢 𝒢') D.vdvd D.dvd_N0 D.dvd_N0' (three_stepSide_le_ellT 𝒢.S hL hj n le_rfl)
    (hs ▸ three_stepSide_le_ellT 𝒢'.S hL' hj' n le_rfl) k hkX hx

theorem _root_.CoreLean.RetainedUnit.StepGrid.StepCorr.inj {D : StepGrid 𝒢 𝒢' O O' Z Z'} {k l : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)}
    {k' : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)} (h : D.StepCorr k k') (h' : D.StepCorr l k') : k = l := by
  obtain ⟨hkX, e⟩ := h
  obtain ⟨hlX, e'⟩ := h'
  exact imgIdx_inj (G := D.W) (StepGrid.mM_same 𝒢 𝒢') D.vdvd D.dvd_N0 D.dvd_N0' (e.trans e'.symm)

/-- The image of a cube of the step is unique. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.StepCorr.right_unique {D : StepGrid 𝒢 𝒢' O O' Z Z'}
    {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)} {k' l' : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)} (h : D.StepCorr k k') (h' : D.StepCorr k l') :
    k' = l' := by
  obtain ⟨hkX, e⟩ := h
  obtain ⟨hlX, e'⟩ := h'
  exact e.symm.trans e'

/-! ### The potentials -/

/-- The sites within `2L^{m_M+n}` of a site of `Ẑ` lie in `X̂`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.deep_near (D : StepGrid 𝒢 𝒢' O O' Z Z') {x : Site (SequenceAverages.N0 𝒢.S)}
    (hx : 𝒢.S.ef x ∈ Z) {w : Fin 4 → ℤ} (hw : ∀ ν, |w ν| ≤ 2 * ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ)) : ofs x w ∈ D.W.X := by
  have h1 : 0 < 𝒢.S.L ^ (𝒢.S.mM + n) := pow_pos 𝒢.S.Lpos _
  exact ⟨x, hx, (dinf_ofs_self_le x (B := 2 * 𝒢.S.L ^ (𝒢.S.mM + n)) fun ν => by push_cast; exact_mod_cast hw ν).trans (by omega)⟩

/-- The cubes `X^♮` of a term with `X̂ ⊆ Y` lie in `Y^{∼3}`. -/
theorem FinerIdx.natural_subset_enlarge {S : SeqDom} {n : ℕ} {hn : n ≤ S.k} (i : FinerIdx hn) {Y : Finset (scaleGrid S n).Idx}
    (hY : i.hat ⊆ Y) : i.natural ⊆ Cubes.enlargeIter 3 Y :=
  (cover_enlargeIter_subset (side_dvd i.1) 3 i.2).trans (Cubes.enlargeIter_mono hY 3)

/-- The map `(j, X) ↦ (j, τ(X))` is injective. -/
theorem FinerIdx.map_inj {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X) (hk : S'.k = S.k)
    (hL : S'.L = S.L) (hM : S'.mM = S.mM) (hnk : n + 1 ≤ S.k) (hw : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hw' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT) {hnS : n ≤ S.k} {hnS' : n ≤ S'.k} {i j : FinerIdx hnS}
    (hi : ∀ x, S.ef x ∈ gset S n i.natural → x ∈ X) (hj : ∀ x, S.ef x ∈ gset S n j.natural → x ∈ X)
    (h : (i.map τ : FinerIdx hnS') = j.map τ) : i = j := by
  have hi' := FinerIdx.subset_cubeS hi
  have hj' := FinerIdx.subset_cubeS hj
  obtain ⟨a, B⟩ := i
  obtain ⟨b, C⟩ := j
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : a = b := h1
  have hinj := (cubeIso τ hk hL hM hnk hw hw' ((Nat.lt_succ_iff.1 a.2).trans (Nat.le_succ n))).injOn
  exact Sigma.ext rfl (heq_of_eq (Finset.coe_injective ((hinj.image_eq_image_iff (Finset.coe_subset.2 hi') (Finset.coe_subset.2 hj')).1 (by
    have h3 := congrArg (fun A : Finset (scaleGrid S' a).Idx => (A : Set (scaleGrid S' a).Idx)) (eq_of_heq h2)
    exact Finset.coe_image.symm.trans (h3.trans Finset.coe_image)))))

/-- **The constituents of the terms with `X̂ ⊆ Y` under a grid map**: the map `(i, k) ↦ (τ(i), τ(k))` of the pairs of a term and a cube of the
step whose function does not vanish on `X^♮`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.exists_constituentMap (D : StepGrid 𝒢 𝒢' O O' Z Z') {Y : Finset (scaleGrid 𝒢.S n).Idx}
    (hYZ : gset 𝒢.S n (Cubes.enlargeIter 3 Y) ⊆ Z) {T : Finset (FinerIdx hj.le)} {T' : Finset (FinerIdx hj'.le)}
    (hT : ∀ i ∈ T, i.hat ⊆ Y → i.map D.τ ∈ T')
    (hsurj : ∀ i' ∈ T', i'.hat ⊆ Y.image (cubeφ D.τ n) → ∃ i ∈ T, i.hat ⊆ Y ∧ i.map D.τ = i')
    (hne : Nonempty (Σ _ : {i // i ∈ T'}, Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n))) :
    ∃ e : (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) → Σ _ : {i // i ∈ T'}, Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n),
      (∀ c ∈ T.attach.sigma fun j => stepActive 𝒢.S n j.1.natural, c.1.1.hat ⊆ Y →
        e c ∈ (T'.attach.sigma fun j => stepActive 𝒢'.S n j.1.natural) ∧ (e c).1.1 = c.1.1.map D.τ ∧ D.StepCorr c.2 (e c).2) ∧
      ∀ c' ∈ T'.attach.sigma fun j => stepActive 𝒢'.S n j.1.natural, c'.1.1.hat ⊆ Y.image (cubeφ D.τ n) →
        ∃ c ∈ T.attach.sigma fun j => stepActive 𝒢.S n j.1.natural, c.1.1.hat ⊆ Y ∧ e c = c' := by
  have hkk : 𝒢'.S.k = 𝒢.S.k := D.W.hk
  have hLL := StepGrid.L_same 𝒢 𝒢'
  have hMM := StepGrid.mM_same 𝒢 𝒢'
  have hnat : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → 𝒢.S.ef x ∈ Z := fun i hY x hx =>
    hYZ ((ef_mem_gset_iff hj.le).2 (i.natural_subset_enlarge hY ((ef_mem_gset_iff hj.le).1 hx)))
  have hnear : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ nearZ 𝒢.S n Z := fun i hY x hx =>
    sub_nearZ _ _ _ (hnat i hY x hx)
  have hnm : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → (i.map D.τ : FinerIdx hj'.le).natural = i.natural.image (cubeφ D.τ n) := fun i hY =>
    FinerIdx.natural_map D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide (hnear i hY)
  have hex : ∀ c ∈ T.attach.sigma fun j => stepActive 𝒢.S n j.1.natural, c.1.1.hat ⊆ Y →
      ∃ c' : Σ _ : {i // i ∈ T'}, Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n),
        c' ∈ (T'.attach.sigma fun j => stepActive 𝒢'.S n j.1.natural) ∧ c'.1.1 = c.1.1.map D.τ ∧ D.StepCorr c.2 c'.2 := by
    rintro ⟨⟨i, hi⟩, k⟩ hc hY
    obtain ⟨x, hx, hxk⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hc).2).2
    obtain ⟨k', hk'⟩ := D.exists_stepCorr (fun w hw => D.deep_near (hnat i hY x hx) hw) hxk
    refine ⟨⟨⟨i.map D.τ, hT i hi hY⟩, k'⟩, Finset.mem_sigma.2 ⟨Finset.mem_attach _ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, D.τ.map x, ?_, ?_⟩⟩,
      rfl, hk'⟩
    · show 𝒢'.S.ef (D.τ.map x) ∈ gset 𝒢'.S n (i.map D.τ : FinerIdx hj'.le).natural
      rw [hnm i hY]
      exact map_mem_gset D.τ hkk hLL hMM hj hj.le hj'.le (FinerIdx.natural_subset_cubeS (hnear i hY)) (hnear i hY x hx) hx
    · exact (hk'.zeta (hnear i hY x hx)).trans_ne hxk
  choose! e he using hex
  refine ⟨e, he, ?_⟩
  rintro ⟨⟨i', hi'⟩, k'⟩ hc hY'
  obtain ⟨i, hi, hY, rfl⟩ := hsurj i' hi' hY'
  obtain ⟨y, hy, hyk⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hc).2).2
  have hy' : 𝒢'.S.ef y ∈ gset 𝒢'.S n (i.natural.image (cubeφ D.τ n)) := hnm i hY ▸ hy
  obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_mem_gset D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide hj.le hj'.le (hnear i hY) hy'
  obtain ⟨k, hk⟩ := D.exists_stepCorr' (hnear i hY x hx) (fun w hw => D.deep_near (hnat i hY x hx) hw) hyk
  have hmem : (⟨⟨i, hi⟩, k⟩ : Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) ∈
      T.attach.sigma fun j => stepActive 𝒢.S n j.1.natural :=
    Finset.mem_sigma.2 ⟨Finset.mem_attach _ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, fun h0 => hyk ((hk.zeta (hnear i hY x hx)).trans h0)⟩⟩
  obtain ⟨-, h1, h2⟩ := he _ hmem hY
  exact ⟨_, hmem, hY, Sigma.ext (Subtype.ext h1) (heq_of_eq (h2.right_unique hk))⟩

/-- **`prop:r-potentials-pairs`(iv)**, on the map `Y ↦ τ(Y)`: for two settings of `prop:r-potentials-pairs` with a grid map, at the quadruple
`Quad.move U₁ v₁` and the form `A` and at their images, for `Y^{∼3} ⊆ Z`, if `(j, X) ↦ (j, τ(X))` maps the terms with `X̂ ⊆ Y` onto the terms
of the second setting with centres in `τ(Y)` and `f'_{(j,τ(X))}(q') = f_{(j,X)}(q)` for the pairs `q'` corresponding on the sites of `X^{∼3}`
to a moved pair `q` at which `f_{(j,X)}` is formed, then `𝐕'_𝐑(τ(Y); τ_*q, τ_*A) = 𝐕_𝐑(Y; q, A)`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.pairPot_transport (D : StepGrid 𝒢 𝒢' O O' Z Z') {cΓ : ℝ} (hW : D.WalksCorr cΓ)
    (hZ : 𝒢.ZCond Z) (h27 : 27 ≤ 𝒢.S.R) (h27' : 27 ≤ 𝒢'.S.R) (hγ : 0 ≤ γ) (hcc : F.ccube ≤ 1 / 256) (hκ : 0 < κp) (hC₁₉ : 0 ≤ C₁₉)
    (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (hmn' : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hYZ : gset 𝒢.S n (Cubes.enlargeIter 3 Y) ⊆ Z) (hR : YRegion D.W (wcells 𝒢.S n mw hmw hC Y))
    {U₁ : Config N (SequenceAverages.N0 (TT))}
    {v₁ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))}
    {U' : Config N (SequenceAverages.N0 (TT'))}
    {v' : Form1 N (SequenceAverages.N0 (TT')) × Form2 N (SequenceAverages.N0 (TT')) × Form0 N (SequenceAverages.N0 (TT')) ×
      Form1 N (SequenceAverages.N0 (TT'))} {g : ℝ} {A : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)}
    (hΦ : D.W.QuadCorr (gset 𝒢.S n Y) (Quad.move U₁ v₁) (Quad.move U' v'))
    (hadmΓ : WalkFamilies.Admissible O.hD F.RW
      (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
      ((TT).ef ⁻¹' gset 𝒢.S n Y) (Quad.move U₁ v₁))
    {V : Config N (SequenceAverages.N0 𝒢.S)} {V' : Config N (SequenceAverages.N0 𝒢'.S)} {B₁ : Form1 N (SequenceAverages.N0 𝒢.S)}
    {B₁' : Form1 N (SequenceAverages.N0 𝒢'.S)} {α α' κ₀ κ₀' Bb Bb' η η' cζ cζ' : ℝ} {ϱ ϱ' : Fin (n + 1) → ℝ} {m m' : MoveNums}
    {T : Finset (FinerIdx hj.le)} {T' : Finset (FinerIdx hj'.le)} {P : FinerIdx hj.le → BaseForms N 𝒢.S}
    {P' : FinerIdx hj'.le → BaseForms N 𝒢'.S}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))}
    {𝔇' : FinerIdx hj'.le → Set (Config N (SequenceAverages.N0 𝒢'.S) × Form1 N (SequenceAverages.N0 𝒢'.S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    {f' : FinerIdx hj'.le → Config N (SequenceAverages.N0 𝒢'.S) × Form1 N (SequenceAverages.N0 𝒢'.S) → ℂ}
    (hs : PairPotSetting (S := 𝒢.S) O U₁ v₁ g A V B₁ α T P 𝔇 f m κ₀ Bb η cζ ϱ Y)
    (hs' : PairPotSetting (S := 𝒢'.S) O' U' v' g (D.W.transportNL A) V' B₁' α' T' P' 𝔇' f' m' κ₀' Bb' η' cζ' ϱ' (Y.image (cubeφ D.τ n)))
    (hT : ∀ i ∈ T, i.hat ⊆ Y → i.map D.τ ∈ T')
    (hsurj : ∀ i' ∈ T', i'.hat ⊆ Y.image (cubeφ D.τ n) → ∃ i ∈ T, i.hat ⊆ Y ∧ i.map D.τ = i')
    (hff : ∀ i ∈ T, i.hat ⊆ Y → ∀ H₁ : Form1 N (SequenceAverages.N0 𝒢.S), (∀ ν x, H₁ ν x ∈ G.lieC) → ∀ h < m.ts,
      FieldBounds 𝒢.S i.dom n V F.β h H₁ → ∀ h' < m'.ts, FieldBounds 𝒢'.S (i.map D.τ : FinerIdx hj'.le).dom n V' F.β h' (D.W.transportF1L D.W.X H₁) →
        f' (i.map D.τ) (pairMove hG (quadPair (Quad.move U' v')) (D.W.transportF1L D.W.X H₁)) = f i (pairMove hG (quadPair (Quad.move U₁ v₁)) H₁)) :
    layerPot (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) T' (fun i => pairFn hG (quadPair (Quad.move U' v')) (f' i))
        hs'.layerSetting.conn_reads (Y.image (cubeφ D.τ n)) =
      layerPot (S := 𝒢.S) O (Quad.move U₁ v₁) g A T (fun i => pairFn hG (quadPair (Quad.move U₁ v₁)) (f i))
        hs.layerSetting.conn_reads Y := by
  have hnat : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → 𝒢.S.ef x ∈ Z := fun i hY x hx =>
    hYZ ((ef_mem_gset_iff hj.le).2 (i.natural_subset_enlarge hY ((ef_mem_gset_iff hj.le).1 hx)))
  have hnear : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ nearZ 𝒢.S n Z := fun i hY x hx =>
    sub_nearZ _ _ _ (hnat i hY x hx)
  have hYc : Y ⊆ cubeS 𝒢.S (nearZ 𝒢.S n Z) n := fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_nearZ _ _ _ (hYZ
    ((ef_mem_gset_iff hj.le).2 (by
      have h1 : (stepGrid 𝒢.S hj.le).cubeOf (refSite (N := SequenceAverages.N0 𝒢.S) 𝒢.S.L 𝒢.S.mM n q) = q := by
        rw [← centre_eq_refSite 𝒢.S hj.le q]; exact CubeGrid.cubeOf_centre (g := stepGrid 𝒢.S hj.le) q
      exact h1.symm ▸ Cubes.subset_enlargeIter 3 Y hq)))⟩
  have hhat : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → (i.map D.τ : FinerIdx hj'.le).hat = i.hat.image (cubeφ D.τ n) := fun i hY =>
    FinerIdx.hat_map D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj (hnear i hY)
  have hnm : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → (i.map D.τ : FinerIdx hj'.le).natural = i.natural.image (cubeφ D.τ n) := fun i hY =>
    FinerIdx.natural_map D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj 𝒢.wide 𝒢'.wide (hnear i hY)
  unfold layerPot cauchyPot
  rcases isEmpty_or_nonempty (Σ _ : {i // i ∈ T'}, Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)) with hne | hne
  · have hq : Nonempty (Fin (StepCubes.stepQ 𝒢'.S n)) := ⟨⟨0, zero_lt_two.trans_le (StepCubes.two_le_stepQ 𝒢'.S n)⟩⟩
    exact (constituentPot_eq_zero (S := 𝒢'.S) _ fun c _ => isEmptyElim c).trans (constituentPot_eq_zero (S := 𝒢.S) _ fun c _ hY =>
      isEmptyElim (α := Σ _ : {i // i ∈ T'}, Fin 4 → Fin (StepCubes.stepQ 𝒢'.S n)) ⟨⟨_, hT c.1.1 c.1.2 hY⟩, fun _ => hq.some⟩).symm
  · obtain ⟨e, he, hesurj⟩ := D.exists_constituentMap hYZ hT hsurj hne
    have hsub : ∀ c ∈ T.attach.sigma fun j => stepActive 𝒢.S n j.1.natural, c.1.1.hat ⊆ Y → (e c).1.1.hat ⊆ Y.image (cubeφ D.τ n) :=
      fun c hc hY => ((congrArg FinerIdx.hat (he c hc hY).2.1).trans (hhat _ hY)).subset.trans (Finset.image_subset_image hY)
    refine D.constituentPot_transport hW hZ h27 h27' hγ hcc hκ hC₁₉ hmn hmn' hYc hR hΦ hadmΓ e (fun c hc hY => (he c hc hY).1) ?_ hesurj ?_ ?_
      (fun c _ hY => hs.data c.1.1 c.1.2 hY) ?_
      (fun c _ hY p hp => analyticAt_cauchyConstituent _ fun t ht => hs.layerSetting.analyticAt c.1.2 hY hp ht) ?_ ?_
    · intro c hc hY d hd hY' h
      obtain ⟨-, h1, h2⟩ := he c hc hY
      obtain ⟨-, h3, h4⟩ := he d hd hY'
      rw [← h] at h3 h4
      exact Sigma.ext (Subtype.ext (FinerIdx.map_inj D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj 𝒢.wide 𝒢'.wide
        (hnear _ hY) (hnear _ hY') (h1.symm.trans h3))) (heq_of_eq (h2.inj h4))
    · exact fun c hc hY => (congrArg FinerIdx.hat (he c hc hY).2.1).trans (hhat _ hY)
    · exact fun c hc hY => ⟨FinerIdx.natural_subset_cubeS (hnear _ hY), (congrArg FinerIdx.natural (he c hc hY).2.1).trans (hnm _ hY)⟩
    · exact fun c hc hY => hs'.data (e c).1.1 (e c).1.2 (hsub c hc hY)
    · exact fun c hc hY p hp => analyticAt_cauchyConstituent _ fun t ht => hs'.layerSetting.analyticAt (e c).1.2 (hsub c hc hY) hp ht
    · intro c hc hY p hp p' hp' hcar
      have h1 := hs.layerSetting.fieldBounds c.1.2 hY hp
      have h2 := hs'.layerSetting.fieldBounds (e c).1.2 (hsub c hc hY) hp'
      have e0 : n - n - 1 = 0 := by omega
      rw [e0, pow_zero, mul_one] at h1 h2
      have hXY : c.1.1.hat ∪ (Y \ c.1.1.hat) = Y := Finset.union_sdiff_of_subset hY
      have hXY' : (e c).1.1.hat ∪ (Y.image (cubeφ D.τ n) \ (e c).1.1.hat) = Y.image (cubeφ D.τ n) := Finset.union_sdiff_of_subset (hsub c hc hY)
      -- the form of the second setting is the transport of that of the first one
      have hHH : rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (e c).1.1.hat (Y.image (cubeφ D.τ n) \ (e c).1.1.hat) p' =
          D.W.transportF1L D.W.X (rangedField (S := 𝒢.S) O (Quad.move U₁ v₁) g A c.1.1.hat (Y \ c.1.1.hat) p) := by
        funext μ' y
        obtain ⟨μ, rfl⟩ := D.τ.σ.surjective μ'
        by_cases h : ∃ z ∈ D.W.X, D.W.τ.map z = y
        · obtain ⟨z, hz, rfl⟩ := h
          exact (hcar.1 z hz μ).trans (transportF1L_map (W := D.W) _ hz μ).symm
        · refine (rangedField_eq_zero (hs'.data (e c).1.1 (e c).1.2 (hsub c hc hY)) hp' (x := y) (fun hy => h ?_) _).trans (transportF1L_off (W := D.W) _ h _).symm
          rw [hXY'] at hy
          obtain ⟨z, hz, hzy⟩ := exists_map_eq_of_mem_gset D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj 𝒢.wide 𝒢'.wide hj.le hj'.le
            (B := Y) (fun x hx => sub_nearZ _ _ _ (hYZ (gset_mono (Cubes.subset_enlargeIter 3 Y) hx))) hy
          exact ⟨z, sub_nearZ _ _ _ (hYZ (gset_mono (Cubes.subset_enlargeIter 3 Y) hz)), hzy⟩
      have hd : (e c).1.1.dom = (c.1.1.map D.τ : FinerIdx hj'.le).dom := congrArg FinerIdx.dom (he c hc hY).2.1
      have h3 := D.cauchyConstituent_pairFn (X₁ := c.1.1.dom) (X₂ := (c.1.1.map D.τ : FinerIdx hj'.le).dom) (Φ := Quad.move U₁ v₁) (Φ' := Quad.move U' v')
        hs.V_mem hs'.V_mem hs.β_le hs.η_pos hs.η_lt hs'.η_pos hs'.η_lt hs.cζ_nonneg hs'.cζ_nonneg
        (rangedField_mem_lieC O _ g A _ _ p) h1 (hd ▸ h2) hHH (hs.zeta c.2 _) (hs'.zeta (e c).2 _) (fun z hz => (he c hc hY).2.2.zeta hz) (hff c.1.1 c.1.2 hY)
      exact (congrArg (fun i => cauchyConstituent (pairFn hG (quadPair (Quad.move U' v')) (f' i)) (StepCubes.stepZeta 𝒢'.S n (e c).2)
        (rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (e c).1.1.hat (Y.image (cubeφ D.τ n) \ (e c).1.1.hat) p'))
        (he c hc hY).2.1).trans h3

end Grid

end CoreLean.WilsonLoop

end
