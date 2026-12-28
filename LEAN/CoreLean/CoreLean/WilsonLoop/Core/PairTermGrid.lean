module

public import CoreLean.WilsonLoop.Core.PairPotGrid

@[expose] public section

/-!
# The terms of the operation at corresponding moved pairs

Core (`BALABAN_CORE.tex`), `prop:r-potentials-pairs`(iv) and `cor:step-r-invariance`(ii): the terms of a density are covariant under the isometries of the grid:
under the translations at all pairs of their domains, and under the isometries which permute the directions at the real pairs. The potentials evaluate the terms at
the pairs moved by complex forms. For a permutation of the directions the equality at these pairs follows by continuation from the real forms.

* `PairsCorr`: two pairs correspond on the bonds, and in the second entry on the interior bonds, of a set under a grid map.
* `StepGrid.dom_image`: the set of the image of a term is the image of its set.
* `StepGrid.pairMove_corr`: the pairs moved by `H` and by `τ_*H`.
* `StepGrid.pairTerm_map`: the term and its image take the same values along the moved pairs.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths WalkLocal
  BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Pairs

variable {hG : G.LieInput} {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

/-- **Two pairs which correspond under a grid map** at the bonds of `X`, the second entries at the interior bonds. -/
def PairsCorr (τ : GridMap S S' n X₀) (X : Set (Tor (ellT S.L S.mT))) (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (q' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')) : Prop :=
  (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q'.1 (τ.σ μ) (τ.map x) = q.1 μ x) ∧
    ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q'.2 (τ.σ μ) (τ.map x) = q.2 μ x

/-- The moved pairs of two pairs which agree on `X` agree there. -/
theorem pairMove_congr {X : Set (Tor (ellT S.L S.mT))} {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (H : Form1 N (SequenceAverages.N0 S)) (h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q.1 μ x = q'.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q.2 μ x = q'.2 μ x) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (pairMove hG q H).1 μ x = (pairMove hG q' H).1 μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (pairMove hG q H).2 μ x = (pairMove hG q' H).2 μ x := by
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) H q.1 μ x = expMul (aC S) H q'.1 μ x := fun μ x hx => by
    show expU _ * q.1 μ x = expU _ * q'.1 μ x
    rw [h1 μ x hx]
  refine ⟨e1, fun μ x hx => ?_⟩
  show movedSecond S hG q.1 q.2 H 0 μ x = movedSecond S hG q'.1 q'.2 H 0 μ x
  rw [movedSecond_zero, movedSecond_zero, h2 μ x hx, current_congr_interior hG e1 hx, current_congr_interior hG h1 hx]

end Pairs

section Grid

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')]
  {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'

/-- **The set of the image of a term** is the image of its set. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.dom_image (D : StepGrid 𝒢 𝒢' O O' Z Z') {i : FinerIdx hj.le}
    (hi : ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ nearZ 𝒢.S n Z) :
    fineSet 𝒢'.S (i.map D.τ : FinerIdx hj'.le).dom = D.τ.map '' fineSet 𝒢.S i.dom := by
  have hkk : 𝒢'.S.k = 𝒢.S.k := D.W.hk
  have hLL := StepGrid.L_same 𝒢 𝒢'
  have hMM := StepGrid.mM_same 𝒢 𝒢'
  ext y
  constructor
  · intro hy
    have h1 : 𝒢'.S.ef y ∈ gset 𝒢'.S n (i.natural.image (cubeφ D.τ n)) := by
      rw [← FinerIdx.natural_map D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide (hnS' := hj'.le) hi]
      exact (i.map D.τ : FinerIdx hj'.le).dom_subset hy
    obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_mem_gset D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide hj.le hj'.le hi h1
    exact ⟨x, (FinerIdx.mem_dom_map D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide hi (hi x hx)).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (FinerIdx.mem_dom_map D.τ hkk hLL hMM hj 𝒢.wide 𝒢'.wide hi (hi x (i.dom_subset hx))).2 hx

/-- **The pairs moved by `H` and by `τ_*H`** correspond on the set of a term near `Z`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.pairMove_corr (D : StepGrid 𝒢 𝒢' O O' Z Z') {i : FinerIdx hj.le}
    (hbox : ∀ x ∈ fineSet 𝒢.S i.dom, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 4) → ofs x w ∈ D.W.X)
    {Ws : Set (Tor (ellT D.W.T.L D.W.T.mT))} {Φ : Quad (TT) N} {Φ' : Quad (TT') N} (hΦ : D.W.QuadCorr Ws Φ Φ')
    {H : Form1 N (SequenceAverages.N0 𝒢.S)} (hH : ∀ ν x, H ν x ∈ G.lieC) :
    PairsCorr D.τ i.dom (pairMove hG (quadPair Φ) H) (pairMove hG (quadPair Φ') (D.W.transportF1L D.W.X H)) := by
  have hQ : D.W.QBox4 i.dom Φ Φ' := fun x hx w hw =>
    ⟨hbox x hx w hw, (hΦ.1 _ (hbox x hx w hw)).1, (hΦ.1 _ (hbox x hx w hw)).2.1, (hΦ.1 _ (hbox x hx w hw)).2.2.1, (hΦ.1 _ (hbox x hx w hw)).2.2.2⟩
  have hZX : D.W.T.ef ⁻¹' i.dom ⊆ D.W.X := fun x hx => by
    have h0 := hbox x hx 0 fun ν => by simp
    have e : ofs x 0 = x := LatticePaths.ofs_zero x
    exact e ▸ h0
  have key : ∀ μ, ∀ x ∈ fineSet 𝒢.S i.dom, _ := fun μ x hx =>
    pairMove_map hG (S := 𝒢.S) (S' := 𝒢'.S) D.W.a0_eq (q := quadPair Φ) (q' := quadPair Φ') (H := H) (H' := D.W.transportF1L D.W.X H)
      (hQ.box.agreeOn hZX hx) (fun w hw ν => by
        have e : ofs (D.τ.map x) (w ∘ D.τ.σ.symm) = D.τ.map (ofs x w) := (D.W.map_ofs4 (hZX hx) hw (hbox x hx w hw)).symm
        exact (congrArg (D.W.transportF1L D.W.X H (D.τ.σ ν)) e).trans (transportF1L_map (W := D.W) H (hbox x hx w hw) ν)) μ (quadPair_map hZX hQ hx μ)
  have e1 : projF hG 𝒢'.S (D.W.transportF1L D.W.X H) = D.W.transportF1L D.W.X H := projF_of_mem (S := 𝒢'.S) (transportF1L_mem_lieC (W := D.W) hG hH)
  rw [e1, projF_of_mem hH] at key
  exact ⟨fun μ x hx => (key μ x hx.1).1, fun μ x hx => (key μ x hx.1.1).2⟩

/-- **A term and its image along the moved pairs** (`prop:r-potentials-pairs`(iv)): at the pairs moved by `H` and by `τ_*H`, with the numbers of `H` and of
`τ_*H` less than `t_*`. The terms correspond at the corresponding pairs of the sets `𝔇`, `𝔇'`, for permuted directions at the real pairs. Either the directions are
fixed and the sets contain the moved pairs over the pairs of the forms `P`, `P'`, or these forms are real. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.pairTerm_map (D : StepGrid 𝒢 𝒢' O O' Z Z') {i : FinerIdx hj.le}
    (hi : ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ nearZ 𝒢.S n Z)
    (hbox : ∀ x ∈ fineSet 𝒢.S i.dom, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 4) → ofs x w ∈ D.W.X)
    {Ws : Set (Tor (ellT D.W.T.L D.W.T.mT))} {Φ : Quad (TT) N} {Φ' : Quad (TT') N} (hΦ : D.W.QuadCorr Ws Φ Φ')
    {V : Config N (SequenceAverages.N0 𝒢.S)} (hV : ∀ μ x, V μ x ∈ G.carrier) {V' : Config N (SequenceAverages.N0 𝒢'.S)} (hV' : ∀ μ x, V' μ x ∈ G.carrier)
    {β ϱ ϱ' : ℝ} {m : MoveNums} {P : BaseForms N 𝒢.S} {P' : BaseForms N 𝒢'.S}
    {𝔇 : Set (Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))}
    {𝔇' : Set (Config N (SequenceAverages.N0 𝒢'.S) × Form1 N (SequenceAverages.N0 𝒢'.S))}
    {f : Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    {f' : Config N (SequenceAverages.N0 𝒢'.S) × Form1 N (SequenceAverages.N0 𝒢'.S) → ℂ}
    (h : PairTerm (S := 𝒢.S) hG V (quadPair Φ) β m i P 𝔇 f ϱ)
    (h' : PairTerm (S := 𝒢'.S) hG V' (quadPair Φ') β m (i.map D.τ : FinerIdx hj'.le) P' 𝔇' f' ϱ')
    (hcov : ∀ q ∈ 𝔇, ∀ q' ∈ 𝔇', D.τ.σ = 1 ∨ IsRealPair G q → PairsCorr D.τ i.dom q q' → f' q' = f q)
    (hmv : (D.τ.σ = 1 ∧ (∀ H : Form1 N (SequenceAverages.N0 𝒢.S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < m.ts, FieldBounds 𝒢.S i.dom n V β t H →
        pairMove hG (P.cfg V, P.second V) H ∈ 𝔇) ∧
      ∀ H : Form1 N (SequenceAverages.N0 𝒢'.S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < m.ts, FieldBounds 𝒢'.S (i.map D.τ : FinerIdx hj'.le).dom n V' β t H →
        pairMove hG (P'.cfg V', P'.second V') H ∈ 𝔇') ∨ P.IsReal G ∧ P'.IsReal G)
    {H : Form1 N (SequenceAverages.N0 𝒢.S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < m.ts) (hb : FieldBounds 𝒢.S i.dom n V β t H)
    {t' : ℝ} (ht' : t' < m.ts) (hb' : FieldBounds 𝒢'.S (i.map D.τ : FinerIdx hj'.le).dom n V' β t' (D.W.transportF1L D.W.X H)) :
    f' (pairMove hG (quadPair Φ') (D.W.transportF1L D.W.X H)) = f (pairMove hG (quadPair Φ) H) := by
  have hT : ∀ {H : Form1 N (SequenceAverages.N0 𝒢.S)}, (∀ ν x, H ν x ∈ G.lieC) → ∀ ν x, D.W.transportF1L D.W.X H ν x ∈ G.lieC := fun hH =>
    transportF1L_mem_lieC (W := D.W) hG hH
  -- the values over the pairs of the forms
  have key : ∀ {H : Form1 N (SequenceAverages.N0 𝒢.S)}, (∀ ν x, H ν x ∈ G.lieC) → pairMove hG (P.cfg V, P.second V) H ∈ 𝔇 →
      pairMove hG (P'.cfg V', P'.second V') (D.W.transportF1L D.W.X H) ∈ 𝔇' → D.τ.σ = 1 ∨ IsRealPair G (pairMove hG (P.cfg V, P.second V) H) →
        f' (pairMove hG (quadPair Φ') (D.W.transportF1L D.W.X H)) = f (pairMove hG (quadPair Φ) H) := fun {H} hHc d1 d2 hr => by
    obtain ⟨a1, a2⟩ := pairMove_congr (hG := hG) (X := i.dom) (q := quadPair Φ) (q' := (P.cfg V, P.second V)) H h.cfg h.second
    obtain ⟨b1, b2⟩ := pairMove_congr (hG := hG) (X := (i.map D.τ : FinerIdx hj'.le).dom) (q := quadPair Φ') (q' := (P'.cfg V', P'.second V'))
      (D.W.transportF1L D.W.X H) h'.cfg h'.second
    obtain ⟨c1, c2⟩ := D.pairMove_corr hbox hΦ hHc
    have hN := D.W.eight_lt_N0
    have hN7 : 7 ≤ SequenceAverages.N0 𝒢.S := by
      have h1 : (2 * 4 : ℤ) < (SequenceAverages.N0 𝒢.S : ℤ) := hN.1
      omega
    have hN7' : 7 ≤ SequenceAverages.N0 𝒢'.S := by
      have h1 : (2 * 4 : ℤ) < (SequenceAverages.N0 𝒢'.S : ℤ) := hN.2
      omega
    have hsub : fineSet 𝒢.S i.dom ⊆ nearZ 𝒢.S n Z := fun x hx => hi x (i.dom_subset hx)
    have himg := D.dom_image hi (hj' := hj')
    refine (h'.reads _ _ b1 b2).trans (Eq.trans ?_ (h.reads _ _ a1 a2).symm)
    refine hcov _ d1 _ d2 hr ⟨fun μ x hx => ?_, fun μ x hx => ?_⟩
    · exact (b1 _ _ (himg ▸ (bondsOf_mapW_iff D.τ hN7 hN7' hsub (hsub hx.1) μ).2 hx)).symm.trans ((c1 μ x hx).trans (a1 μ x hx))
    · exact (b2 _ _ (himg ▸ (interior_mapW_iff D.τ hN7 hN7' hsub (hsub hx.1.1) μ).2 hx)).symm.trans ((c2 μ x hx).trans (a2 μ x hx))
  rcases hmv with ⟨hσ, c1, c2⟩ | ⟨hP, hP'⟩
  · exact key hH (c1 H hH t ht hb) (c2 _ (hT hH) t' ht' hb') (.inl hσ)
  -- the continuation from the real forms
  have hf : ∀ {H : Form1 N (SequenceAverages.N0 𝒢.S)}, (∀ ν x, H ν x ∈ G.lieC) → pairFn hG (quadPair Φ) f H = f (pairMove hG (quadPair Φ) H) := fun hH =>
    congrArg (fun K => f (pairMove hG (quadPair Φ) K)) (projF_of_mem hH)
  have hf' : ∀ {H : Form1 N (SequenceAverages.N0 𝒢.S)}, (∀ ν x, H ν x ∈ G.lieC) →
      pairFn hG (quadPair Φ') f' (D.W.transportF1L D.W.X H) = f' (pairMove hG (quadPair Φ') (D.W.transportF1L D.W.X H)) := fun hH =>
    congrArg (fun K => f' (pairMove hG (quadPair Φ') K)) (projF_of_mem (S := 𝒢'.S) (hT hH))
  rw [← hf hH, ← hf' hH]
  refine eq_of_real_guarded_map (S := 𝒢.S) (S' := 𝒢'.S) (X := i.dom) (Xs := (i.map D.τ : FinerIdx hj'.le).dom) (β := β) (ts := m.ts) (E := 1) hV hV' one_pos
    (D.W.transportF1L D.W.X) (fun H => transportF1L_star (W := D.W) H)
    (Φ₁ := fun H => pairFn hG (quadPair Φ') f' (D.W.transportF1L D.W.X H)) (Φ₂ := pairFn hG (quadPair Φ) f)
    (fun H hH t ht _ hb => AnalyticAt.comp (g := pairFn hG (quadPair Φ') f') (h'.formFam.holo _ (hT hH) t ht (by rwa [mul_one] at hb))
      ((D.W.transportF1L D.W.X).analyticAt H))
    (fun H hH t ht hb _ => h.formFam.holo H hH t ht hb) (fun H hH t ht hb hbw => ?_) hG hH (max_lt ht ht') (hb.mono_h (le_max_left _ _))
    (by rw [mul_one]; exact hb'.mono_h (le_max_right _ _))
  have hHc : ∀ ν x, H ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)
  have hH' : ∀ ν x, D.W.transportF1L D.W.X H ν x ∈ G.lie := fun ν x => GaugeGroup.mem_lie_iff.2 ⟨hT hHc ν x, by
    have e := congrFun (congrFun (transportF1L_star (W := D.W) H) ν) x
    have e2 : (fun ν x => (H ν x).conjTranspose) = H := funext fun ν => funext fun x => (GaugeGroup.mem_lie_iff.1 (hH ν x)).2
    exact e.symm.trans (congrArg (fun K => D.W.transportF1L D.W.X K ν x) e2)⟩
  -- the moved pairs over the pairs of the forms
  obtain ⟨_, -, f1⟩ := h.fam
  obtain ⟨_, -, f2⟩ := h'.fam
  have d1 := f1.mem H hHc t ht hb
  have d2 := f2.mem _ (hT hHc) t ht (by rwa [mul_one] at hbw)
  have hreal : IsRealPair G (P.cfg V, P.second V) := by
    have h1 := hP.pair_mem hG hV
    exact ⟨h1.1, h1.2⟩
  show pairFn hG (quadPair Φ') f' (D.W.transportF1L D.W.X H) = _
  rw [hf hHc, hf' hHc]
  exact key hHc d1 d2 (.inr (isRealPair_pairMove hreal hH))

end Grid

end CoreLean.WilsonLoop

end
