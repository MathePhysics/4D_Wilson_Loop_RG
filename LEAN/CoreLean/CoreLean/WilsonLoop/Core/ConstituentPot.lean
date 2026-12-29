module

public import CoreLean.WilsonLoop.Core.RangedField
public import CoreLean.WilsonLoop.Core.RangedConstituents

/-!
# The potentials of constituents which read the field outside their centres

`prop:cauchy-potentials`(iv) (Core, `BALABAN_CORE.tex`): a constituent has a centre `X̂`, a connected set of cubes of
`π_n`, and a function `K` of the forms, which reads the form on the cubes of a set `Y^♮ ⊃ X̂`, every cube of which lies in
a connected union of at most `13` cubes of `Y^♮` which contains a cube of `X̂`, and which vanishes if the form vanishes on
the cubes of a set `S`. The potential of `Y` is the number `𝐕(Y)` of `lem:ranged-constituents` for the functions
`s ↦ K(𝓗°(s))` of the parameters of the cubes of `Y` outside the centre.

* `StepConstituent`: the constituents; `StepConstituent.fn`: the function of the parameters.
* `constituentPot`: the potential; `isRanged_fn`: the hypotheses (a) to (d) of `lem:ranged-constituents`.
* `norm_constituentPot_le`: the part (iii); `sum_constituentPot`: the part (i).
* `constituentPot_eq_zero`: the potential vanishes unless `Y` contains a centre.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

open Finset

/-! ### The constituents -/

/-- **A constituent**: its centre `X`, the cubes `Yn` on which its function `K` reads the form, and the cubes `S₀`
such that `K` vanishes at the forms which vanish there. -/
structure StepConstituent (N : ℕ) [NeZero N] (S : SeqDom) (n : ℕ) where
  X : Finset (scaleGrid S n).Idx
  Yn : Finset (scaleGrid S n).Idx
  S₀ : Finset (scaleGrid S n).Idx
  K : Form1 N (SequenceAverages.N0 S) → ℂ
  isConn : Cubes.IsConn X
  subset : X ⊆ Yn
  link : ∀ q ∈ Yn, ∃ W ⊆ Yn, Cubes.IsConn W ∧ q ∈ W ∧ (W ∩ X).Nonempty ∧ #W ≤ 13
  reads : ∀ H H' : Form1 N (SequenceAverages.N0 S),
    (∀ μ x, S.ef x ∈ gset S n Yn → H μ x = H' μ x) → K H = K H'
  vanishes : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n S₀ → H μ x = 0) → K H = 0

/-- The parameters of the cubes of `σ₀`, continued by zero to all the cubes. -/
def extPar {σ₀ : Finset (scaleGrid S n).Idx} (s : {Δ // Δ ∈ σ₀} → ℂ) (Δ : (scaleGrid S n).Idx) : ℂ :=
  if h : Δ ∈ σ₀ then s ⟨Δ, h⟩ else 0

/-- **The function `f_𝔠(s) = K(𝓗°(s))`**, the form at the parameters of the cubes of `Y` outside the centre. -/
def StepConstituent.fn (c : StepConstituent N S n) {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (q : Quad (TT) N) (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (Y : Finset (scaleGrid S n).Idx)
    (s : {Δ // Δ ∈ c.Xᶜ} → ℂ) : ℂ :=
  c.K (rangedField O q g A c.X (Y \ c.X) (extPar s))

/-- **The potential `𝐕(Y)` of the constituents `c_i`, `i ∈ T`** (`prop:cauchy-potentials`(iv)). -/
def constituentPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (q : Quad (TT) N) (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) {ι : Type*} (T : Finset ι)
    (c : ι → StepConstituent N S n) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  rangedPotential (g := stepGrid S hj.le) T univ (fun i => (c i).X) (fun i => (c i).Yn) (fun i => (c i).Xᶜ)
    (fun _ _ => 12) (fun i => (c i).fn O q g A Y) Y

section Lemmata

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)}

  {ι : Type*} {T : Finset ι} {c : ι → StepConstituent N S n} {Y : Finset (scaleGrid S n).Idx}

theorem extPar_of_mem {σ₀ : Finset (scaleGrid S n).Idx} (s : {Δ // Δ ∈ σ₀} → ℂ) {Δ : (scaleGrid S n).Idx}
    (h : Δ ∈ σ₀) : extPar s Δ = s ⟨Δ, h⟩ := dite_eq_left h

theorem norm_extPar_lt {σ₀ : Finset (scaleGrid S n).Idx} {s : {Δ // Δ ∈ σ₀} → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ Δ, ‖s Δ‖ < R) (Δ : (scaleGrid S n).Idx) : ‖extPar s Δ‖ < R := by
  unfold extPar
  split_ifs
  · exact hs _
  · rwa [norm_zero]

theorem analyticAt_extPar {σ₀ : Finset (scaleGrid S n).Idx} (s : {Δ // Δ ∈ σ₀} → ℂ) (Δ : (scaleGrid S n).Idx) :
    AnalyticAt ℂ (fun s : {Δ // Δ ∈ σ₀} → ℂ => extPar s Δ) s := by
  unfold extPar
  split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : {Δ // Δ ∈ σ₀} => ℂ) ⟨Δ, h⟩).analyticAt s
  · exact analyticAt_const

theorem mM_add_le (S : SeqDom) (hn : n ≤ S.k) : S.mM + n ≤ S.mT + S.k := by
  have := S.mM_le
  omega

/-- A site lies in one cube of `π_n` only. -/
theorem mem_of_mem_gset (hn : n ≤ S.k) {X' : Finset (scaleGrid S n).Idx} {r : (scaleGrid S n).Idx}
    {x : Site (SequenceAverages.N0 S)} (hr : S.ef x ∈ gset S n {r}) (hx : S.ef x ∈ gset S n X') : r ∈ X' := by
  rw [gset_eq_gcells] at hr hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hr
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 hx
  obtain rfl := cell_unique (mM_add_le S hn) (gcells_subset_lat hn _ (mem_coe.2 ha))
    (gcells_subset_lat hn _ (mem_coe.2 hb)) hxa hxb
  obtain ⟨r', hr', rfl⟩ := mem_image.1 ha
  rw [mem_singleton.1 hr'] at hb
  exact (gctr_mem_gcells hn).1 hb

theorem exists_mem_of_mem_gset {X' : Finset (scaleGrid S n).Idx} {z : Tor (ellT S.L S.mT)} (hz : z ∈ gset S n X') :
    ∃ r ∈ X', z ∈ gset S n {r} := by
  obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hz
  exact ⟨r, hr, Set.mem_iUnion₂.2 ⟨r, mem_singleton_self r, hzr⟩⟩

/-- The value `f_𝔠(s)` at parameters which vanish outside `σ`, by the form with the parameters of the cubes of `σ`
in `Y`. -/
theorem StepConstituent.fn_eq (c : StepConstituent N S n) (h : FieldData O U' v g A c.X (Y \ c.X))
    {σ : Finset {Δ // Δ ∈ c.Xᶜ}} {s : {Δ // Δ ∈ c.Xᶜ} → ℂ} (hs : ∀ Δ, ‖s Δ‖ < Real.exp κp)
    (hs0 : ∀ Δ ∉ σ, s Δ = 0) :
    c.fn O (Quad.move U' v) g A Y s = c.K (rangedField O (Quad.move U' v) g A c.X
      (WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ∩ (Y \ c.X)) (extPar s)) := by
  unfold StepConstituent.fn
  refine congrArg c.K (rangedField_restrict h inter_subset_right (norm_extPar_lt (Real.exp_pos _) hs)
    fun d hd hdσ => ?_)
  have hX : d ∈ c.Xᶜ := mem_compl.2 (mem_sdiff.1 hd).2
  exact (extPar_of_mem s hX).trans (hs0 _ fun hσ => hdσ (mem_inter.2 ⟨mem_paramCubes.2 ⟨hX, hσ⟩, hd⟩))

/-- **The hypotheses (a) to (d) of `lem:ranged-constituents`** for the function of a constituent, with
`P(q) = P_𝔠 = c_P = 12`, `D_𝔠 = 1`, and `𝒜` the set of all the cubes. -/
theorem StepConstituent.isRanged_fn (c : StepConstituent N S n) (h : FieldData O U' v g A c.X (Y \ c.X)) :
    IsRanged (g := stepGrid S hj.le) univ 12 c.X c.Yn c.S₀ c.Xᶜ (fun _ => 12) 12 1 (Real.exp κp)
      (c.fn O (Quad.move U' v) g A Y) where
  isConn := c.isConn
  subset := c.subset
  disjoint := disjoint_compl_left
  Pc_le := le_rfl
  P_le _ _ := le_rfl
  exists_link := c.link
  le_card _ _ _ _ _ hP := absurd hP (lt_irrefl _)
  depends σ s s' hs hs' hs0 hs0' hss := by
    rw [c.fn_eq h hs hs0, c.fn_eq h hs' hs0']
    set W := WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ∩ (Y \ c.X) with hW
    have hd := h.mono (W := W) inter_subset_right
    have hp := norm_extPar_lt (n := n) (Real.exp_pos κp) hs
    have hp' := norm_extPar_lt (n := n) (Real.exp_pos κp) hs'
    refine c.reads _ _ fun μ x hx => ?_
    by_cases hxW : S.ef x ∈ gset S n (c.X ∪ W)
    · obtain ⟨r, hr, hxr⟩ := exists_mem_of_mem_gset hxW
      have hrY := mem_of_mem_gset hj.le hxr hx
      refine rangedField_congr hd (mM_add_le S hj.le) hp hp' (singleton_subset_iff.2 hr) (fun Δ hΔ hl => ?_) hxr μ
      obtain ⟨r', hr', hl⟩ := hl
      obtain rfl := mem_singleton.1 hr'
      -- the component of `r'` is one of those which the function reads
      have hsub : c.X ∪ W ⊆ c.X ∪ WilsonLoop.paramCubes (g := stepGrid S hj.le) σ := union_subset_union_right inter_subset_left
      have hC : Cubes.component (c.X ∪ WilsonLoop.paramCubes (g := stepGrid S hj.le) σ) r' ∈
          Cubes.components (c.X ∪ WilsonLoop.paramCubes (g := stepGrid S hj.le) σ) :=
        Cubes.mem_components.2 ⟨r', hsub hr, rfl⟩
      have hrC := Cubes.self_mem_component (hsub hr)
      obtain ⟨hΔX, hΔσ⟩ := mem_paramCubes.1 (mem_inter.1 hΔ).1
      have h1 := hss _ hC (Or.inr ⟨⟨r', mem_inter.2 ⟨hrC, hrY⟩⟩, ⟨r', mem_inter.2 ⟨hrC, mem_univ _⟩⟩⟩) ⟨Δ, hΔX⟩ hΔσ
        (Cubes.mem_component.2 ⟨mem_union_right _ (mem_inter.1 hΔ).1, hl.mono hsub⟩)
      exact (extPar_of_mem s hΔX).trans (h1.trans (extPar_of_mem s' hΔX).symm)
    · exact (rangedField_eq_zero hd hp hxW μ).trans (rangedField_eq_zero hd hp' hxW μ).symm
  vanishes σ hσ s hs hs0 := by
    rw [c.fn_eq h hs hs0]
    refine c.vanishes _ fun μ x hx => rangedField_eq_zero (h.mono inter_subset_right)
      (norm_extPar_lt (Real.exp_pos _) hs) (fun hxW => ?_) μ
    obtain ⟨r, hr, hxr⟩ := exists_mem_of_mem_gset hxW
    exact disjoint_left.1 hσ (union_subset_union_right inter_subset_left hr) (mem_of_mem_gset hj.le hxr hx)

/-- The function of a constituent is holomorphic where `K` is holomorphic at the forms. -/
theorem StepConstituent.analyticAt_fn (c : StepConstituent N S n) (h : FieldData O U' v g A c.X (Y \ c.X))
    (hK : ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ c.K (rangedField O (Quad.move U' v) g A c.X (Y \ c.X) p))
    (s : {Δ // Δ ∈ c.Xᶜ} → ℂ) (hs : ∀ Δ, ‖s Δ‖ < Real.exp κp) :
    AnalyticAt ℂ (c.fn O (Quad.move U' v) g A Y) s :=
  AnalyticAt.comp_of_eq (hK _ (norm_extPar_lt (Real.exp_pos _) hs))
    (analyticAt_rangedField h (analyticAt_extPar s) (norm_extPar_lt (Real.exp_pos _) hs)) rfl

/-- Only the constituents with the centre in `Y` contribute to the potential of `Y`. -/
theorem constituentPot_filter (q : Quad (TT) N) :
    constituentPot O q g A T c Y = constituentPot O q g A (T.filter fun i => (c i).X ⊆ Y) c Y := by
  unfold constituentPot rangedPotential
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · refine sum_eq_zero fun σ hσ => absurd ?_ hi
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact subset_of_mem_rangedHulls (g := stepGrid S hj.le) hσ.2

/-- **The potential vanishes unless `Y` contains a centre.** -/
theorem constituentPot_eq_zero (q : Quad (TT) N) (h : ∀ i ∈ T, ¬ (c i).X ⊆ Y) : constituentPot O q g A T c Y = 0 := by
  rw [constituentPot_filter, filter_eq_empty_iff.2 h]
  unfold constituentPot rangedPotential
  rw [sum_empty]

/-- **The bound of the potentials** (`prop:cauchy-potentials`(iv), `eq:cauchy-potentials`): if `K_i` is holomorphic at the
forms `𝓗°(s)` of the polydisc and bounded there by `Bd i`, then for `13(18κ' + 1) ≤ κ₁ - 1`
`|𝐕(Y)| ≤ e^{-κ'd_n(Y)} Σ_i Bd_i e^{κ'd_n(X̂_i)}`, the sum over the constituents with the centre in `Y` for which a cube
of `Y` is a cube of `S`. -/
theorem norm_constituentPot_le (hY : Cubes.IsConn Y)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v g A (c i).X (Y \ (c i).X))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c i).K (rangedField O (Quad.move U' v) g A (c i).X (Y \ (c i).X) p))
    {Bd : ι → ℝ} (hB : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ‖(c i).K (rangedField O (Quad.move U' v) g A (c i).X (Y \ (c i).X) p)‖ ≤ Bd i)
    {κ' : ℝ} (hκ' : 0 ≤ κ') (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1) :
    ‖constituentPot O (Quad.move U' v) g A T c Y‖ ≤ Real.exp (-(κ' * linearSize S n (gset S n Y))) *
      ∑ i ∈ T with (c i).X ⊆ Y ∧ (Y ∩ (c i).S₀).Nonempty,
        Bd i * Real.exp (κ' * linearSize S n (gset S n (c i).X)) := by
  have hmem : ∀ i ∈ T.filter (fun i => (c i).X ⊆ Y), i ∈ T ∧ (c i).X ⊆ Y := fun i hi => mem_filter.1 hi
  have h1 := norm_rangedPotential_le (g := stepGrid S hj.le) (E := ℂ) (T.filter fun i => (c i).X ⊆ Y) (𝒜 := univ)
    (cP := 12) (fun i => (c i).X) (fun i => (c i).Yn) (S₀ := fun i => (c i).S₀) (fun i => (c i).Xᶜ) (fun _ _ => 12)
    (Pc := fun _ => 12) (Dc := fun _ => 1) (fun i => (c i).fn O (Quad.move U' v) g A Y) (κ₁ := κp) (K := Bd)
    (by linarith only [hκκ, hκ']) (fun i hi => (c i).isRanged_fn (hd i (hmem i hi).1 (hmem i hi).2))
    (fun i hi => (c i).analyticAt_fn (hd i (hmem i hi).1 (hmem i hi).2) (hK i (hmem i hi).1 (hmem i hi).2))
    (fun i hi s hs => hB i (hmem i hi).1 (hmem i hi).2 _ (norm_extPar_lt (Real.exp_pos _) hs)) hκ'
    (by push_cast; linarith only [hκκ]) hY
  rw [constituentPot_filter]
  refine h1.trans (le_of_eq ?_)
  rw [linSize_stepGrid hj.le hY, neg_mul, filter_filter]
  refine congrArg _ (sum_congr (by ext i; simp only [mem_filter]; tauto) fun i _ => ?_)
  rw [linSize_stepGrid hj.le (c i).isConn]

/-- **The sum of the potentials** (`prop:cauchy-potentials`(i) for (iv)): over the connected sets `Y` it is the sum of
the values `K_i(𝓗°(1, …, 1))`, the hypotheses holding on the torus. -/
theorem sum_constituentPot (hκ : 1 ≤ κp) (hd : ∀ i ∈ T, FieldData O U' v g A (c i).X (univ \ (c i).X))
    (hK : ∀ i ∈ T, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c i).K (rangedField O (Quad.move U' v) g A (c i).X (univ \ (c i).X) p))
    {Bd : ι → ℝ} (hB : ∀ i ∈ T, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ‖(c i).K (rangedField O (Quad.move U' v) g A (c i).X (univ \ (c i).X) p)‖ ≤ Bd i) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), constituentPot O (Quad.move U' v) g A T c Y =
      ∑ i ∈ T, (c i).K (rangedField O (Quad.move U' v) g A (c i).X (univ \ (c i).X) fun _ => 1) := by
  have h1 := sum_rangedPotential (g := stepGrid S hj.le) (E := ℂ) T (𝒜 := univ) (cP := 12) (fun i => (c i).X)
    (fun i => (c i).Yn) (S₀ := fun i => (c i).S₀) (fun i => (c i).Xᶜ) (fun _ _ => 12)
    (Pc := fun _ => 12) (Dc := fun _ => 1) (fun i => (c i).fn O (Quad.move U' v) g A univ) (κ₁ := κp) (K := Bd) hκ
    (fun i hi => (c i).isRanged_fn (hd i hi)) (fun i hi => (c i).analyticAt_fn (hd i hi) (hK i hi))
    (fun i hi s hs => hB i hi _ (norm_extPar_lt (Real.exp_pos _) hs))
  refine (sum_congr rfl fun Y _ => ?_).trans (h1.trans (sum_congr rfl fun i hi => ?_))
  · -- the terms with the hull `Y` read the parameters of the cubes of `Y` only
    unfold constituentPot rangedPotential
    refine sum_congr rfl fun i hi => sum_congr rfl fun σ hσ => ?_
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hsub : WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ⊆ Y := by
      exact paramCubes_subset_of_mem_rangedHulls (g := stepGrid S hj.le) hσ.2
    have hdY : FieldData O U' v g A (c i).X (Y \ (c i).X) := (hd i hi).mono (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    have hpX : WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ⊆ (c i).Xᶜ := fun Δ hΔ => (mem_paramCubes.1 hΔ).choose
    have e1 : WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ∩ (Y \ (c i).X) = WilsonLoop.paramCubes (g := stepGrid S hj.le) σ :=
      inter_eq_left.2 fun Δ hΔ => mem_sdiff.2 ⟨hsub hΔ, mem_compl.1 (hpX hΔ)⟩
    have e2 : WilsonLoop.paramCubes (g := stepGrid S hj.le) σ ∩ (univ \ (c i).X) = WilsonLoop.paramCubes (g := stepGrid S hj.le) σ :=
      inter_eq_left.2 fun Δ hΔ => mem_sdiff.2 ⟨mem_univ _, mem_compl.1 (hpX hΔ)⟩
    have hKY : ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
        AnalyticAt ℂ (c i).K (rangedField O (Quad.move U' v) g A (c i).X (Y \ (c i).X) p) := fun p hp => by
      obtain ⟨pY, hpY, hpY'⟩ : ∃ pY : (scaleGrid S n).Idx → ℂ, (∀ Δ ∈ Y, pY Δ = p Δ) ∧ ∀ Δ ∉ Y, pY Δ = 0 :=
        ⟨fun Δ => if Δ ∈ Y then p Δ else 0, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
      have hp' : ∀ Δ, ‖pY Δ‖ < Real.exp κp := fun Δ => by
        by_cases h : Δ ∈ Y
        · rw [hpY Δ h]; exact hp Δ
        · rw [hpY' Δ h, norm_zero]; exact Real.exp_pos _
      have e3 : rangedField O (Quad.move U' v) g A (c i).X (Y \ (c i).X) p =
          rangedField O (Quad.move U' v) g A (c i).X (univ \ (c i).X) pY :=
        (rangedField_params _ fun Δ hΔ => (hpY Δ (mem_sdiff.1 hΔ).1).symm).trans
          (rangedField_restrict (hd i hi) (sdiff_subset_sdiff (subset_univ _) subset_rfl) hp' fun Δ hΔ hΔY =>
            hpY' Δ fun h => hΔY (mem_sdiff.2 ⟨h, (mem_sdiff.1 hΔ).2⟩)).symm
      rw [e3]
      exact hK i hi _ hp'
    refine congrArg (HSMul.hSMul _) ?_
    exact term_congr_on _ σ (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) ((c i).analyticAt_fn hdY hKY)
      ((c i).analyticAt_fn (hd i hi) (hK i hi)) fun s hs hs0 => by
        show (c i).fn O _ g A Y s = (c i).fn O _ g A univ s
        rw [(c i).fn_eq hdY hs hs0, (c i).fn_eq (hd i hi) hs hs0]
        exact congrArg (fun W => (c i).K (rangedField O (Quad.move U' v) g A (c i).X W (extPar s))) (e1.trans e2.symm)
  · refine congrArg (c i).K (rangedField_params _ fun Δ hΔ => ?_)
    exact dite_eq_left (mem_compl.2 (mem_sdiff.1 hΔ).2)

end Lemmata

end CoreLean.WilsonLoop

end
