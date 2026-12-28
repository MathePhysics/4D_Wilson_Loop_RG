module

public import CoreLean.WilsonLoop.Core.TorusMoves
public import CoreLean.WilsonLoop.Core.TorusNewTerms
public import CoreLean.WilsonLoop.Core.TorusCollectedSum
public import CoreLean.WilsonLoop.Core.TorusCore

@[expose] public section

/-!
# The New `𝐑`-Terms of a Step on Two Tori

Two steps on two tori with the same constants form the same new `𝐑`-terms along a map of the grids, if the old regular terms, the old `𝐑`-terms, and the classes on which they are defined correspond
(`cor:step-r-invariance`(ii)): the pairs at which the terms are formed are carried, and the values are the same.

## Main Statements

* `RTermFamily.Agrees.pairs_map`: the domains and the values of an old term along a map of the grids, for families which agree on the small domains.
* `newR_corr`: **the new `𝐑`-terms along a map of the grids**.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators GridMaps CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Family

variable {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))} {τ : GridMap S S' n X₀}

/-- **An old term along a map of the grids**: if two families agree on the small domains, the domains and the values of a term and of its image agree at corresponding pairs. -/
theorem RTermFamily.Agrees.pairs_map (hs : SameScales S S' n) (hτ : τ.isId = false) (hσ : τ.σ = 1) {i : ℕ} {hi : i ≤ S.k} {hi' : i ≤ S'.k} {R : RTermFamily N (stepGrid S hi)}
    {R' : RTermFamily N (stepGrid S' hi')} {d : ℕ} (hA : R.Agrees R' d) (hv : ∀ μ, (d : ℤ) ∣ τ.v μ) {𝔘 : (X : Finset (stepGrid S hi).Idx) → Set (PairOn N (R.sites X))}
    {ρ : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ ϱ κ) (hin : i ≤ n + 1) {B : Finset (stepGrid S hi).Idx} (hB : B ∈ Cubes.domains (stepGrid S hi).num)
    (hB' : B.image (cubeφ τ i) ∈ Cubes.domains (stepGrid S' hi').num) {X : Set (Tor (ellT S.L S.mT))} (hX : fineSet S X ⊆ X₀)
    (hBX : (R.sites B : Set (Site (SequenceAverages.N0 S))) ⊆ fineSet S X) {Q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    {Q' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')} (h : PairsCorr τ X Q Q') :
    (Q ∈ R.pairSet B ↔ Q' ∈ R'.pairSet (B.image (cubeφ τ i))) ∧ (Q ∈ R.pairSet B → R'.onPairs (B.image (cubeφ τ i)) Q' = R.onPairs B Q) := by
  -- the pullback of the second pair, at all bonds
  let P : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) := (fun μ x => Q'.1 μ (τ.map x), fun μ x => Q'.2 μ (τ.map x))
  have h1 : (P ∈ R.pairSet B ↔ Q ∈ R.pairSet B) ∧ R.onPairs B P = R.onPairs B Q := hR.onPairs_congr hB hBX
    (fun μ x hx => by have := h.1 μ x hx; rwa [hσ] at this) fun μ x hx => by have := h.2 μ x hx; rwa [hσ] at this
  have hY : ∀ z ∈ (R.sites B : Set (Site (SequenceAverages.N0 S))), (fun μ => z ((1 : Equiv.Perm (Fin 4)) μ)) ∈ X₀ := fun z hz => hX (hBX hz)
  let L := τ.permShift hτ 1 (fun _ => 0) hv (fun _ => dvd_zero _) _ hY
  have hL : ∀ z ∈ R.sites B, L.map z = τ.map z := fun z hz => funext fun ν => by
    refine (τ.permShift_map hτ hσ 1 _ hv _ _ hY (Finset.mem_coe.2 hz) ν).trans ?_
    rw [Int.cast_zero, add_zero]
    rfl
  have hsub : (stepGrid S hi).unionSites B ⊆ R.sites B := CubeGrid.unionSites_mono (Cubes.subset_enlargeIter _ _)
  have himg : ((stepGrid S hi).unionSites B).image L.map = (stepGrid S' hi').unionSites (B.image (cubeφ τ i)) := by
    refine Finset.coe_injective ?_
    rw [Finset.coe_image]
    exact (Set.image_congr fun z hz => hL z (hsub (Finset.mem_coe.1 hz))).trans (image_unionSites τ hs hin hi hi' fun z hz => hX (hBX (hsub (Finset.mem_coe.1 hz))))
  obtain ⟨a, b⟩ := hA.agree B hB _ hB' L himg (pairRestrict (R.sites B) P) (pairRestrict (R'.sites _) Q') fun μ z hz _ =>
    have e := hL z (mem_bondsIn.1 hz).1
    ⟨congrArg (Q'.1 μ) e, congrArg (Q'.2 μ) e⟩
  exact ⟨h1.1.symm.trans a, fun hq => (b (h1.1.2 hq)).trans h1.2⟩

end Family

variable [CompactSpace G.carrier]

section Compare

variable {K K' : StepConsts G} {n : ℕ} {𝒢 : StepGeometry K.hG K.R₀ K.P₀ K.ν K.κ K.ᾱ₀ K.a₀v K.a₁v K.B₃ K.εBF K.cloc K.k n K.eM}
  {𝒢' : StepGeometry K'.hG K'.R₀ K'.P₀ K'.ν K'.κ K'.ᾱ₀ K'.a₀v K'.a₁v K'.B₃ K'.εBF K'.cloc K'.k n K'.eM} {𝒞 : StepCouplings K.ref 𝒢 K.ᾱ₀ K.ᾱ₁ K.E₁} {𝒞' : StepCouplings K'.ref 𝒢' K'.ᾱ₀ K'.ᾱ₁ K'.E₁}
  {X : FluctStep (K.𝔫.withThreshold (5 / 3 * K.s.ϑ n)) 𝒢 𝒞} {X' : FluctStep (K'.𝔫.withThreshold (5 / 3 * K'.s.ϑ n)) 𝒢' 𝒞'}
  {O : StepObjs K.hG K.𝔫.rM K.F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U K.𝔫.γ K.Bv K.κp K.c₁₂ K.C₁₉ K.a₃ K.a₅ K.cloc K.C₁₇}
  {O' : StepObjs K'.hG K'.𝔫.rM K'.F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U K'.𝔫.γ K'.Bv K'.κp K'.c₁₂ K'.C₁₉ K'.a₃ K'.a₅ K'.cloc K'.C₁₇} {mv mv' : MoveNums} {Bb Bb' cΓ cΓ' tb tb' : ℝ}

/-- **The new `𝐑`-terms along a map of the grids** (`cor:step-r-invariance`(ii)): two steps on tori with the same constants, couplings, and cut-offs; `τ` maps a connected set `W` of cubes of the scale
`n + 1` onto `W'`. If the old regular terms and the classes of their arguments correspond, as in `newE_corr`, and the old `𝐑`-terms correspond, then `τ` carries the pairs at which the new term is formed,
and the values of the new terms agree where both are defined. -/
theorem newR_corr (e : K' = K) (hK : K.HasCorr) (hN : K.HasWalks) {h0 : 0 < 5 / 3 * K.s.ϑ n} {h1 : 5 / 3 * K.s.ϑ n ≤ K.εmax} {h0' : 0 < 5 / 3 * K'.s.ϑ n} {h1' : 5 / 3 * K'.s.ϑ n ≤ K'.εmax}
    (hBr : 𝒢.Q.Br = K.Br) (hBr' : 𝒢'.Q.Br = K'.Br) (hB1 : 1 ≤ K.Br) (hB1' : 1 ≤ K'.Br) (hg : 𝒞.g = K.s.g n) (hg' : 𝒞'.g = K'.s.g n) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j)
    (hχ : ∀ b s, X.cut.χ b s = if s < K.s.ϑ n then 1 else 0) (hχ' : ∀ b s, X'.cut.χ b s = if s < K'.s.ϑ n then 1 else 0) (hR : X.SpaceRadii K.Br K.ᾱ₀ K.ᾱ₁) (hs : SameScales 𝒢.S 𝒢'.S n)
    (hOD : 𝒢.OD.IsTorus) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) (hWc : (scaleGrid 𝒢.S (n + 1)).Conn W) (τ : GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S (X.gs W))) (hσ : τ.σ = 1)
    {W' : Finset (scaleGrid 𝒢'.S (n + 1)).Idx} (hW' : W' ⊆ X'.ΛF) (hWc' : (scaleGrid 𝒢'.S (n + 1)).Conn W') (hon : τ.map '' fineSet 𝒢.S (X.gs W) = fineSet 𝒢'.S (X'.gs W'))
    {𝒪 : ℕ → RealPairSets 𝒢.S N} {𝒪' : ℕ → RealPairSets 𝒢'.S N}
    (hset : ∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ q ∈ (𝒞.T j).dom.set Y, ∃ U A', (q, U) ∈ 𝒪 j Y ∧ PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A')
    (h𝒪 : ∀ j, 1 ≤ j → j ≤ n → CarriedBy τ (X.gs W) j (𝒪 j) (𝒪' j))
    (hE : ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ Y', IsLocDomain 𝒢'.S j Y' → τ.map '' fineSet 𝒢.S Y = fineSet 𝒢'.S Y' → ∀ x ∈ fineSet 𝒢.S Y, 𝒢.S.ef x ∈ 𝒢.S.TL j →
      ∀ (q : RetainedSmallField.PairOn (N := N) 𝒢.S Y) (q' : RetainedSmallField.PairOn (N := N) 𝒢'.S Y') U U', PairCorrOn τ q q' → (q, U) ∈ 𝒪 j Y → (∃ A', PairSpaceRep 𝒢.Q j Y K.ᾱ₀ K.ᾱ₁ K.ᾱ₀ q U A') →
      (q', U') ∈ 𝒪' j Y' → (∃ A'', PairSpaceRep 𝒢'.Q j Y' K'.ᾱ₀ K'.ᾱ₁ K'.ᾱ₀ q' U' A'') → (𝒞'.T j).E Y' q' (𝒢'.S.ef (τ.map x)) = (𝒞.T j).E Y q (𝒢.S.ef x))
    (harg : ∀ j, 1 ≤ j → j ≤ n → CarriedBy τ (X.gs W) j (fun Y => (𝒞.T j).dom.arg Y) fun Y => (𝒞'.T j).dom.arg Y)
    -- the old `𝐑`-terms
    (hmv : mv = K.mv n) (hmv' : mv' = K'.mv n) (htb : tb' = tb) {P : OldRTerms K.hG 𝒢.S 𝒢.step.lt_k.le K.F.β K.κ mv.Λ fun j => K.ϱ j} {P' : OldRTerms K'.hG 𝒢'.S 𝒢'.step.lt_k.le K'.F.β K'.κ mv'.Λ fun j => K'.ϱ j}
    (hsrc : X.StepSource O tb Bb cΓ) (hsrc' : X'.StepSource O' tb' Bb' cΓ') (ν₁ : X.CreatedNums K.F K.κp K.c₁₂ K.C₁₉ P.T mv Bb tb fun j => K.ϱ j)
    (ν₂ : X'.CreatedNums K'.F K'.κp K'.c₁₂ K'.C₁₉ P'.T mv' Bb' tb' fun j => K'.ϱ j) {good : K.P₀.Good} (H : StepMap.GridNums X K.F K.𝔫.γ K.C₁₉ G.isClosed_mats good)
    (hPT : ∀ i : FinerIdx 𝒢.step.lt_k.le, i ∈ P.T ↔ Cubes.IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + K.depth i.1)
    (hPT' : ∀ i : FinerIdx 𝒢'.step.lt_k.le, i ∈ P'.T ↔ Cubes.IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + K'.depth i.1)
    (hRP : ∀ i ∈ P.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → (i.map τ : FinerIdx 𝒢'.step.lt_k.le) ∈ P'.T → ∀ Q Q', PairsCorr τ i.dom Q Q' → Q ∈ (P.R i.1).pairSet i.2 →
      Q' ∈ (P'.R (i.map τ : FinerIdx 𝒢'.step.lt_k.le).1).pairSet (i.map τ : FinerIdx 𝒢'.step.lt_k.le).2 ∧
        (P'.R (i.map τ : FinerIdx 𝒢'.step.lt_k.le).1).onPairs (i.map τ : FinerIdx 𝒢'.step.lt_k.le).2 Q' = (P.R i.1).onPairs i.2 Q)
    -- the pairs
    {q : RetainedSmallField.PairOn (N := N) 𝒢.S (X.gs W)} {q' : RetainedSmallField.PairOn (N := N) 𝒢'.S (X'.gs W')} (hqq : PairCorrOn τ q q') {c₀ c₁ c₀' c₁' : ℝ} (hc₀ : c₀' = c₀) (hc₁ : c₁' = c₁)
    (hRc : X.SpaceRadii K.Br c₀ c₁) (hq : q ∈ FluctStep.localDom (FluctStep.createdInput P hsrc ν₁) hB1 c₀ c₁ W) :
    q' ∈ FluctStep.localDom (FluctStep.createdInput P' hsrc' ν₂) hB1' c₀' c₁' W' ∧
      (q ∈ FluctStep.createdDom (FluctStep.createdInput P hsrc ν₁) W → q' ∈ FluctStep.createdDom (FluctStep.createdInput P' hsrc' ν₂) W' →
        FluctStep.createdR ((K'.pots n).pots h0' h1') (FluctStep.createdInput P' hsrc' ν₂) hW' hWc' q' = FluctStep.createdR ((K.pots n).pots h0 h1) (FluctStep.createdInput P hsrc ν₁) hW hWc q) := by
  subst e hc₀ hc₁ htb
  obtain rfl : mv' = mv := hmv'.trans hmv.symm
  have hK₀ := hK
  obtain ⟨conn, ⟨-, -, -, -, hh, hgrid, -, -⟩, -, -⟩ := hK
  obtain ⟨⟨r, hr, hγr⟩, ⟨conn', h28, w1, w2, w3⟩, hRWM, he, hRX, hRW, hγ⟩ := hN
  have hQ : 𝒢'.Q.Br = 𝒢.Q.Br := hBr'.trans hBr.symm
  have hgg : 𝒞'.g = 𝒞.g := hg'.trans hg.symm
  have hcut : ∀ b b', X'.cut.χ b' = X.cut.χ b := fun b b' => funext fun s => (hχ' b' s).trans (hχ b s).symm
  have hΛ' : X'.gs W' ⊆ 𝒢'.Λ := (gset_mono hW').trans X'.gset_ΛF.subset
  have hTc := termsCorr_of_carried hK₀ X X' hBr hBr' hR hs hW τ hΛ' hon hset h𝒪 hE
  -- the map between the steps
  obtain ⟨m, hm⟩ : ∃ m : StepMap X X' ((K'.pots n).pots h0 h1) W, m.τ = τ :=
    ⟨{  sub := hW
        τ := τ
        sub' := fun x hx => hΛ' (hon.subset ⟨x, hx, rfl⟩)
        Br_eq := hQ
        g_eq := hgg
        cut := fun _ _ _ _ _ _ _ => hcut _ _
        pots := potsCorr_of_terms X _ hW τ hgg hβ hQ hTc }, rfl⟩
  subst hm
  have him : m.im W = W' := by
    have h2 : gfine 𝒢'.S (n + 1) (m.im W) = gfine 𝒢'.S (n + 1) W' := m.D.image_gfine.symm.trans hon
    ext c
    rw [← refSite_mem_gfine 𝒢'.S 𝒢'.step.lt_k (m.im W) c, h2, refSite_mem_gfine 𝒢'.S 𝒢'.step.lt_k W' c]
  subst him
  obtain rfl := m.eq_push (Finset.Subset.refl W) hqq
  -- the old terms
  have hT : ∀ i ∈ P.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → (i.map m.τ : FinerIdx 𝒢'.step.lt_k.le) ∈ P'.T := fun i hi hiW => by
    obtain ⟨a, b, c, d⟩ := (hPT i).1 hi
    have hnear : ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ gfine 𝒢.S (n + 1) W := fun x hx =>
      gset_mono hiW (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))
    exact (hPT' _).2 ⟨((m.D.iso i.1.2.le).conn_iff (FinerIdx.subset_cubeS hnear)).2 a, b.image _, c, d⟩
  have hT' : ∀ i' ∈ P'.T, coarseSet 𝒢'.S 𝒢'.step.lt_k i'.hat ⊆ m.im W → ∃ i ∈ P.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W ∧ i.map m.τ = i' := fun i' hi' hiW => by
    obtain ⟨i, h2, rfl, h3⟩ := m.exists_finerMap_eq i' hiW
    obtain ⟨a, b, c, d⟩ := (hPT' _).1 hi'
    exact ⟨i, (hPT i).2 ⟨h3 a, Finset.image_nonempty.1 b, c, d⟩, h2, rfl⟩
  have hI : m.InputCorr (FluctStep.createdInput P hsrc ν₁) (FluctStep.createdInput P' hsrc' ν₂) :=
    ⟨rfl, rfl, hT, hT', fun i hi hiW Q hQ Q' _ _ h => (hRP i hi hiW (hT i hi hiW) Q Q' h hQ).2⟩
  -- the arguments
  have hargs : ∀ U, PairArgs 𝒢.OD 𝒞.T (X.gs W) (innerPair q) U → ArgsCarried 𝒞' m.τ (X'.gs (m.im W)) (innerPair q) U := by
    intro U hA q₁ U₁ h2 h3 j Y' z' hm hYZ'
    obtain ⟨Y, hYZ, hY, hYY⟩ := exists_domain_map m.τ hs subset_rfl hon hm.2.1 (isCubeUnion_of_le (hm.2.1.trans (Nat.le_succ n)) 𝒢.step.lt_k (isCubeUnion_gset 𝒢.step.lt_k W)) hm.2.2.2.1 hYZ'
    obtain ⟨y, rfl⟩ := ef_mem_range _ (𝒢'.OD.Zs_sub j hm.2.2.1).1
    obtain ⟨x, hx, -⟩ := hYY.ge hm.2.2.2.2.1
    obtain ⟨z, hz, hzT⟩ := exists_mem_TL hY hx
    have h4 := hA j Y z ⟨hm.1, hm.2.1, (hOD.Zs j hm.1 hm.2.1).symm ▸ hzT, hY, hz, (hOD.Λ j hm.1 hm.2.1).symm ▸ subset_univ _⟩ hYZ
    exact harg j hm.1 hm.2.1 Y hYZ hY Y' hm.2.2.2.1 hYY _ h4 _ ((pairsMatch_of_corr hs subset_rfl hon h2 h3).restrict hs subset_rfl hYZ hYY)
  refine ⟨m.localDom_push hs H conn hh hgrid hI (fun i hi hiW Q hQ Q' h => (hRP i hi hiW (hT i hi hiW) Q Q' h hQ).1) hr hγr hB1 hRc hargs hq, fun hd hd' => ?_⟩
  refine m.createdR_map (Finset.Subset.refl W) H conn hh hgrid hI hWc hWc' (fun D₀ => ?_) hd hd' (.inl hσ) hargs
  exact (StepGrid.exists_walksCorr K'.hG G.isClosed_mats conn' K'.R₀ h28 K'.P₀ K'.𝔫.rM K'.F.β K'.F.β_pos K'.F.β_lt K'.F.RW K'.F.hRW).choose_spec.choose_spec.choose_spec.2 rfl rfl
    𝒢.L_eq 𝒢'.L_eq 𝒢.step.sep 𝒢'.step.sep (by rw [𝒢.L_eq, 𝒢.mM_eq]; exact hRWM) w2 he w1 hRX hRW hγ w3 D₀

end Compare

end CoreLean.WilsonLoop

end
