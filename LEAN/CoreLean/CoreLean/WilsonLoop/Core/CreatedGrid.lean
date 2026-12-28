module

public import CoreLean.StepActGridPair
public import CoreLean.StepRate
public import CoreLean.WilsonLoop.Core.CreatedTerms

@[expose] public section

/-!
# The created terms under a grid map

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii): for a second setting on a torus and a grid map `τ` of `X'` which carries the potentials
`𝐕` and `𝐕_𝐑` of the domains `Y` with `Y^{∼3} ⊂ X'`, the terms `𝐑^{(n+1)}(X', q)` and `𝐑'^{(n+1)}(τ(X'), τ_*q)` agree.

* `ActGrid.brel_of_restr`, `ActGrid.quad_restr`: the relation of the bonds, and the transport of a quadruple, for the restriction of the grid
  map to a polymer `Z ⊆ X'`.
* `ActGrid.actH_map_restr`: the activities of the polymers `Z ⊆ X'`.
* `ActGrid.Em_zero_map`: the functions `𝖤(X')` with the mean `0`.
* `createdTerm_map`: **(ii)**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkFamilies WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-- Corresponding bonds of a part `Z` of `P` correspond. -/
theorem _root_.CoreLean.WalkFamilies.ActGrid.brel_of_restr {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : Z ⊆ P) {b : Bd S n} {b' : Bd S' n}
    (h : (D.restr hZ).BRel b b') : D.BRel b b' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact ⟨c, fun w hw => gset_mono hZ (hc w hw), h1, h2⟩

/-- The quadruples on a part `Z` of `P`: if `q'` is the transport of `q` on the image of `P`, it is on the image of `Z`. -/
theorem _root_.CoreLean.WalkFamilies.ActGrid.quad_restr {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : Z ⊆ P)
    {q : Quad (walkSeq S n mw hmw hC) N} {q' : Quad (walkSeq S' n mw hmw' hC') N}
    (h : q'.EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) q) (D.W.τ.map '' gfine S (n + 1) P)) :
    q'.EqOn ((D.restr hZ).W.τ.transportQuad (gfine S (n + 1) Z) q) ((D.restr hZ).W.τ.map '' gfine S (n + 1) Z) := by
  have hs : (D.restr hZ).W.τ.map '' gfine S (n + 1) Z ⊆ D.W.τ.map '' gfine S (n + 1) P := Set.image_mono fun x hx => gset_mono hZ hx
  have h1 := fun x (hx : x ∈ gfine S (n + 1) Z) => D.W.τ.transportQuad_map (Y := gfine S (n + 1) P) q (gset_mono hZ hx) (gset_mono hZ hx)
  have h2 := fun x (hx : x ∈ gfine S (n + 1) Z) => (D.restr hZ).W.τ.transportQuad_map q hx hx
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    refine (h.1 y (hs hy)).trans ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact (h1 x hx).2.2.1.trans (h2 x hx).2.2.1.symm
  · intro μ' y hy hy'
    refine (h.2.1 μ' y (hs hy) (hs hy')).imp (fun e => e.trans ?_) fun e => e.trans ?_
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨μ, rfl⟩ := D.W.τ.σ.surjective μ'
      exact ((h1 x hx).1 μ).trans ((h2 x hx).1 μ).symm
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨μ, rfl⟩ := D.W.τ.σ.surjective μ'
      exact ((h1 x hx).2.2.2 μ).trans ((h2 x hx).2.2.2 μ).symm
  · intro μ' ν' y hy hy1 hy2 hy3
    refine (h.2.2 μ' ν' y (hs hy) (hs hy1) (hs hy2) (hs hy3)).trans ?_
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨μ, rfl⟩ := D.W.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := D.W.τ.σ.surjective ν'
    exact ((h1 x hx).2.1 μ ν).trans ((h2 x hx).2.1 μ ν).symm

/-- The functions `𝖤(X)` as the polymer logarithm of all polymers in `X`, for `X` in `Λ`. -/
theorem Em_eq_polyE {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr]
    {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) (a : Pr → Fd N S n)
    (q : Quad (walkSeq S n mw hmw hC) N) (l : Pr) {X : Finset (scaleGrid S (n + 1)).Idx} (hX : X ⊆ Λ) :
    A.Em d a q l X = polyE S n (fun Z => A.actHm d ∅ Z a q l) X := by
  have key : ∀ (H : Finset (scaleGrid S (n + 1)).Idx → ℂ) (P₁ P₂ : Finset (Finset (scaleGrid S (n + 1)).Idx)), P₁ = P₂ →
      TreeGraph.EX (PolymerGrid.incP P₁) Subtype.val (fun Z => H Z.1) X = TreeGraph.EX (PolymerGrid.incP P₂) Subtype.val (fun Z => H Z.1) X := by
    rintro H P₁ _ rfl; rfl
  unfold ActStep.Em polyE
  refine key (fun Z => A.actHm d ∅ Z a q l) _ _ (Finset.ext fun Z => ?_)
  unfold polyX polyΛ
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, ?_⟩, h.2.2⟩⟩
  obtain ⟨c, hc⟩ := h.2.1.nonempty
  exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell S (n + 1) c⟩, mem_iUnion₂.2 ⟨c, hX (h.2.2 hc), refSite_mem_cell S (n + 1) c⟩⟩

section Data

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Λ' : Finset (scaleGrid S' (n + 1)).Idx} {Λs : Set (Tor (ellT S.L S.mT))}
  {Λs' : Set (Tor (ellT S'.L S'.mT))} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [FiniteDimensional ℂ Pr] {𝓛 : Set Pr}
  {Gm : Type*} {κ E₀ εV t : ℝ}

/-- **Corresponding fields on a part**: fields with values on `S_0(Y)` and `S_0'(τ(Y))` which agree at the bonds which correspond for a part
`Z ⊇ Y'` of `P` agree at all corresponding bonds. -/
theorem _root_.CoreLean.WalkFamilies.ActGrid.field_of_restr {Sb : Set (Bd S n)} {Sb' : Set (Bd S' n)} (hSb : Sb ⊆ bStarO S n)
    (hSb' : Sb' ⊆ bStarO S' n) {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : Z ⊆ P) (hcorr : (D.restr hZ).W.inn.SbCorr Sb Sb')
    {Y : Finset (scaleGrid S n).Idx} (hY : coarseSet S hj Y ⊆ Z)
    (hY' : coarseSet S' hj' (Y.image (D.φ n)) ⊆ Z.image (D.φ (n + 1))) {B : Fd N S n} {B' : Fd N S' n}
    (hB : B ∈ SmallFd G (S₀ S n Sb Y) t) (hB' : B' ∈ SmallFd G (S₀ S' n Sb' (Y.image (D.φ n))) t)
    (h : ∀ b b', (D.restr hZ).BRel b b' → B' b'.1 b'.2 = B b.1 b.2) {b : Bd S n} {b' : Bd S' n} (hb : D.BRel b b') :
    B' b'.1 b'.2 = B b.1 b.2 := by
  by_cases h1 : b ∈ S₀ S n Sb Y
  · obtain ⟨c', hc⟩ := (D.restr hZ).brel_ex hSb hcorr hY h1
    rw [D.brel_uniq hb (D.brel_of_restr hZ hc)]
    exact h b c' hc
  · by_cases h2 : b' ∈ S₀ S' n Sb' (Y.image (D.φ n))
    · obtain ⟨c, hc⟩ := (D.restr hZ).brel_ex' hSb' hcorr hY' h2
      rw [D.brel_uniq' hb (D.brel_of_restr hZ hc)]
      exact h c b' hc
    · exact (hB'.2.1 b'.1 b'.2 h2).trans (hB.2.1 b.1 b.2 h1).symm

/-- **The functions `𝖤(X')` with the mean `0` under a grid map**: for corresponding cut-offs, potentials, and quadruples. -/
theorem _root_.CoreLean.WalkFamilies.ActGrid.Em_zero_map (hΛ : Λs ⊆ stepO S n) (hΛ' : Λs' ⊆ stepO S' n)
    (hP : gset S (n + 1) P ⊆ Λs) (hP' : gset S' (n + 1) (P.image (D.φ (n + 1))) ⊆ Λs') (hPΛ : P ⊆ Λ) (hPΛ' : P.image (D.φ (n + 1)) ⊆ Λ')
    (d : FluctData G S n Λ (bStarΛ S n Λs) 𝓛 ℂ Gm κ E₀ εV t) (d' : FluctData G S' n Λ' (bStarΛ S' n Λs') 𝓛 ℂ Gm κ E₀ εV t)
    (hχ : ∀ b b', D.BRel b b' → b ∈ bStarΛ S n Λs → d'.χ b' = d.χ b) {l : Pr} (hl : l ∈ 𝓛)
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ P → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n (bStarΛ S n Λs) Y) t,
      ∀ B' ∈ SmallFd G (S₀ S' n (bStarΛ S' n Λs') (Y.image (D.φ n))) t, (∀ b b', D.BRel b b' → B' b'.1 b'.2 = B b.1 b.2) →
        d'.V (Y.image (D.φ n)) l B' = d.V Y l B)
    {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    (h𝓛 : IsOpen 𝓛) {U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hU : ∀ μ x, U μ x ∈ G.carrier)
    {U' : Config N (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))} (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    {w : Pr → QuadCoord hG (S := walkSeq S n mw hmw hC)} (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT P CA U (w l))
    {w' : Pr → QuadCoord hG (S := walkSeq S' n mw hmw' hC')} (hw' : AnalyticOnNhd ℂ w' 𝓛)
    (hadm' : ∀ l ∈ 𝓛, A'.AdmT (P.image (D.φ (n + 1))) CA U' (w' l))
    (heq : (WalkFamilies.pt hG U' (w' l)).EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) (WalkFamilies.pt hG U (w l))) (D.W.τ.map '' gfine S (n + 1) P))
    (hgood : D.W.τ.σ = 1 ∨ ∀ (Z : Finset (scaleGrid S (n + 1)).Idx) (hZ : Z ⊆ P), ∀ x ∈ (D.restr hZ).W.inn.X,
      SGoodCOn (S := walkSeq S n mw hmw hC) (D.restr hZ).W.inn.X (WalkFamilies.pt hG U (w l)).U x ((walkSeq S n mw hmw hC).toDomSeq.sc x + 1)) :
    A'.Em d' (fun _ => 0) (WalkFamilies.pt hG U' (w' l)) l (P.image (D.φ (n + 1))) = A.Em d (fun _ => 0) (WalkFamilies.pt hG U (w l)) l P := by
  have hSb : bStarΛ S n Λs ⊆ bStarO S n := fun b hb => hb.1
  have hSb' : bStarΛ S' n Λs' ⊆ bStarO S' n := fun b hb => hb.1
  rw [Em_eq_polyE d' _ _ _ hPΛ', Em_eq_polyE d _ _ _ hPΛ]
  refine polyE_image D.isoP (Finset.Subset.refl P) fun Z hZc hZ => ?_
  have hcorr : (D.restr hZ).W.inn.SbCorr (bStarΛ S n Λs) (bStarΛ S' n Λs') := (D.restr hZ).sbCorr hΛ hΛ' ((gset_mono hZ).trans hP)
    ((gset_mono (Finset.image_subset_image hZ)).trans hP')
  have T0 := (D.restr hZ).sumCorr (d := d) (d' := d') (𝔊₁ := ∅) (𝔊₂ := ∅) hSb hSb' hcorr (hZ.trans hPΛ)
    ((Finset.image_subset_image hZ).trans hPΛ') (by rw [Finset.biUnion_empty]; exact Finset.empty_subset _)
    (by rw [Finset.biUnion_empty, Finset.biUnion_empty, Finset.image_empty])
  have T : TermCorr hj hj' d d' ∅ ∅ ((D.restr hZ).φ n) ((D.restr hZ).ψ n) ((D.restr hZ).φ (n + 1)) ((D.restr hZ).ψ (n + 1)) Z
      (Z.image ((D.restr hZ).φ (n + 1))) (D.restr hZ).BRel id :=
    { toSumCorr := T0
      hν := Set.injOn_id _
      h𝔊 := (Finset.image_empty _).symm
      hD := fun g hg => absurd hg (Finset.notMem_empty g)
      χ := fun b b' hb => hχ b b' (D.brel_of_restr hZ hb)
      V := fun Y hY hYZ l hl B hB B' hB' hBB => hV Y hY.1 (hYZ.trans hZ) l hl B hB B' hB' fun b b' hb =>
        D.field_of_restr hSb hSb' hZ hcorr hYZ ((T0.coarse_map hYZ).subset.trans (Finset.image_subset_image hYZ)) hB hB' hBB hb
      X := fun g hg => absurd hg (Finset.notMem_empty g) }
  have hact := (D.restr hZ).actH_map hSb hSb' hcorr T hc hcond h𝓛 hU hU' hw (fun l hl t ht => (hadm l hl t ht).mono (A.Zm_mono hZ)) hw'
    (fun l hl t ht => (hadm' l hl t ht).mono (A'.Zm_mono (Finset.image_subset_image hZ))) hl (D.quad_restr hZ heq)
    (hgood.imp_right fun g => g Z hZ)
  exact (A'.actHm_zero d' ∅ _ _ _).trans (hact.trans (A.actHm_zero d ∅ _ _ _).symm)

end Data

section Created

variable {Fw : WalkNums} {Q : PairSetting hG S} {Q' : PairSetting hG S'} {Ub : Config N (SequenceAverages.N0 S)}
  {Ub' : Config N (SequenceAverages.N0 S')} {γw B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ g t κ E₀ εV εV' εW : ℝ}
  {O : StepObjs hG rM Fw hj hmw hC ΩD Q Ub γw B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {O' : StepObjs hG rM Fw hj' hmw' hC' ΩD' Q' Ub' γw B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Λ' : Finset (scaleGrid S' (n + 1)).Idx} {Λs : Set (Tor (ellT S.L S.mT))}
  {Λs' : Set (Tor (ellT S'.L S'.mT))} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [FiniteDimensional ℂ Pr] {𝓛 : Set Pr}
  {Gm : Type*} {T : Finset (FinerIdx (Nat.le_of_succ_le hj))} {T' : Finset (FinerIdx (Nat.le_of_succ_le hj'))}
  {f : FinerIdx (Nat.le_of_succ_le hj) → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
  {f' : FinerIdx (Nat.le_of_succ_le hj') → Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S') → ℂ}
  {U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {U' : Config N (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))}
  {w : Pr → QuadCoord hG (S := walkSeq S n mw hmw hC)} {w' : Pr → QuadCoord hG (S := walkSeq S' n mw hmw' hC')}

/-- **`cor:step-r-invariance`(ii)**: for a second setting on a torus and a grid map `τ` of `X'`, with cut-offs which correspond (the same
threshold), and with `𝐕'(τ(Y); τ_*q, τ_*A) = 𝐕(Y; q, A)` and `𝐕'_𝐑(τ(Y); τ_*q, τ_*A) = 𝐕_𝐑(Y; q, A)` for the domains `Y ∈ 𝐃_n` with
`Y^{∼3} ⊂ X'`, the created terms agree: `𝐑'^{(n+1)}(τ(X'), τ_*q) = 𝐑^{(n+1)}(X', q)`. For the potentials `𝐕_𝐑` the hypothesis is
`prop:r-potentials-pairs`(iv) (`StepGrid.pairPot_transport`). If the map permutes the directions, the averages of the quadruple have to be
good on the regions of the walks, as in `activity_locality`. -/
theorem createdTerm_map (hΛ : Λs ⊆ stepO S n) (hΛ' : Λs' ⊆ stepO S' n)
    (hP : gset S (n + 1) P ⊆ Λs) (hP' : gset S' (n + 1) (P.image (D.φ (n + 1))) ⊆ Λs') (hPΛ : P ⊆ Λ) (hPΛ' : P.image (D.φ (n + 1)) ⊆ Λ')
    (d : FluctData G S n Λ (bStarΛ S n Λs) 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t)) (d' : FluctData G S' n Λ' (bStarΛ S' n Λs') 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ (1 / 2 * εV'))
    (hsh' : ∀ μ : Fd N S' n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d'.ShiftBd μ (1 / 2 * εV'))
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hT' : ∀ i ∈ T', Cubes.IsConn i.2 ∧ ReadsOn i.dom (f' i))
    (hE₀ : 0 ≤ E₀) (hεW : 0 < εW) (hεWV : εW ≤ 1 / 2 * εV') (hεV' : 0 < εV')
    (hW : IsFurther G Λ (bStarΛ S n Λs) 𝓛 κ E₀ εW (5 / 3 * t) (createdPot O U w g T f hT P))
    (hW' : IsFurther G Λ' (bStarΛ S' n Λs') 𝓛 κ E₀ εW (5 / 3 * t) (createdPot O' U' w' g T' f' hT' (P.image (D.φ (n + 1)))))
    (hχ : ∀ b b', D.BRel b b' → b ∈ bStarΛ S n Λs → d'.χ b' = d.χ b) {l : Pr} (hl : l ∈ 𝓛)
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ P → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n (bStarΛ S n Λs) Y) (5 / 3 * t),
      ∀ B' ∈ SmallFd G (S₀ S' n (bStarΛ S' n Λs') (Y.image (D.φ n))) (5 / 3 * t), (∀ b b', D.BRel b b' → B' b'.1 b'.2 = B b.1 b.2) →
        d'.V (Y.image (D.φ n)) l B' = d.V Y l B)
    (hVR : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ P → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n (bStarΛ S n Λs) Y) (5 / 3 * t),
      ∀ B' ∈ SmallFd G (S₀ S' n (bStarΛ S' n Λs') (Y.image (D.φ n))) (5 / 3 * t), (∀ b b', D.BRel b b' → B' b'.1 b'.2 = B b.1 b.2) →
        createdPot O' U' w' g T' f' hT' (P.image (D.φ (n + 1))) (Y.image (D.φ n)) l B' = createdPot O U w g T f hT P Y l B)
    {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV (5 / 3 * t))
    (hcond' : ActCond F S cA CA κ εV' (5 / 3 * t)) (h𝓛 : IsOpen 𝓛) (hU : ∀ μ x, U μ x ∈ G.carrier) (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT P CA U (w l)) (hw' : AnalyticOnNhd ℂ w' 𝓛)
    (hadm' : ∀ l ∈ 𝓛, A'.AdmT (P.image (D.φ (n + 1))) CA U' (w' l))
    (heq : (WalkFamilies.pt hG U' (w' l)).EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) (WalkFamilies.pt hG U (w l)))
      (D.W.τ.map '' gfine S (n + 1) P))
    (hgood : D.W.τ.σ = 1 ∨ ∀ (Z : Finset (scaleGrid S (n + 1)).Idx) (hZ : Z ⊆ P), ∀ x ∈ (D.restr hZ).W.inn.X,
      SGoodCOn (S := walkSeq S n mw hmw hC) (D.restr hZ).W.inn.X (WalkFamilies.pt hG U (w l)).U x ((walkSeq S n mw hmw hC).toDomSeq.sc x + 1)) :
    createdTerm A' (d'.addW hsh' hW' hE₀ hεW hεWV hεV') d' U' w' (P.image (D.φ (n + 1))) l =
      createdTerm A (d.addW hsh hW hE₀ hεW hεWV hεV') d U w P l := by
  obtain ⟨a1, -, a3, -⟩ := addW_fields d hsh hW hE₀ hεW hεWV hεV'
  obtain ⟨b1, -, b3, -⟩ := addW_fields d' hsh' hW' hE₀ hεW hεWV hεV'
  unfold createdTerm
  generalize d.addW hsh hW hE₀ hεW hεWV hεV' = e at a1 a3 ⊢
  generalize d'.addW hsh' hW' hE₀ hεW hεWV hεV' = e' at b1 b3 ⊢
  have h1 := D.Em_zero_map hΛ hΛ' hP hP' hPΛ hPΛ' e e' (by rw [a1, b1]; exact hχ) hl
    (fun Y hY hYP l hl B hB B' hB' h => by rw [a3, b3, hV Y hY hYP l hl B hB B' hB' h, hVR Y hY hYP l hl B hB B' hB' h])
    hc hcond' h𝓛 hU hU' hw hadm hw' hadm' heq hgood
  have h2 := D.Em_zero_map hΛ hΛ' hP hP' hPΛ hPΛ' d d' hχ hl hV hc hcond h𝓛 hU hU' hw hadm hw' hadm' heq hgood
  rw [h1, h2]

end Created

end CoreLean.WilsonLoop

end
