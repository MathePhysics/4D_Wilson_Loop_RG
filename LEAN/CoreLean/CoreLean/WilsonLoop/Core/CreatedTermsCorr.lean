module

public import CoreLean.WilsonLoop.Core.CreatedInputOf
public import CoreLean.WilsonLoop.Core.CreatedPotGrid
public import CoreLean.WilsonLoop.Core.InvariantCore

@[expose] public section

/-!
# The old `𝐑`-terms of two steps correspond

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`: "the terms of the two operations correspond". For a translation or a coordinate permutation of the torus,
which preserves the grids `𝗋_j`, both operations are the same, and the terms of the images of the domains are the transports of the terms, by the covariance
of `def:other-terms`(i).

* `StepMap.exists_coarse_preimage`, `StepMap.exists_finerMap_eq`: the domains whose neighbourhood lies in `τ(W)` are images of domains.
* `RTermFamily.IsBounded.transport`, `RTermFamily.IsBounded.onPairs_transport`: the covariance of a term, for the pairs on the lattice.
* `StepMap.inputCorr_symm`: the correspondence of the terms under a translation or a permutation.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The covariance of a term** in the form of the transport along a symmetry of the grid (`def:other-terms`(i)): for a translation if the set fits in half the
torus, for a coordinate permutation at a real pair. -/
theorem RTermFamily.IsBounded.transport {n : ℕ} [NeZero n] {π ρ : CubeGrid n} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))}
    {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ ϱ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {h : LatticeSymm π.num} (hh : h ∈ π.gridSymms ρ)
    {Y : Finset π.Idx} (hY : Y = X.image h.site) (e : R.sites Y = (R.sites X).image (π.liftSymm h).site) {q : PairOn N (R.sites X)} (hq : q ∈ R.domain X)
    (hc : h.perm = 1 ∧ (FitsHalfTorus (R.sites X) ∨ h.shift = 0) ∨ h.shift = 0 ∧ q.IsReal G) : R Y (q.transport (π.liftSymm h) e) = R X q := by
  obtain ⟨hs, hcen⟩ := CubeGrid.mem_gridSymms.1 hh
  rcases hc with ⟨hp, hf | h0⟩ | ⟨h0, hr⟩
  · obtain ⟨t, rfl⟩ : ∃ t, h = LatticeSymm.translation t := ⟨h.shift, LatticeSymm.ext hp (funext hs) rfl⟩
    obtain rfl : Y = t +ᵥ X := hY.trans (LatticeSymm.image_translation_site t X)
    have e1 : q.transport (π.liftSymm (LatticeSymm.translation t)) e = q.translate (π.centre t) (R.sites_vadd t X) :=
      PairOn.transport_translation (π.centre t) (R.sites_vadd t X) q
    rw [e1]
    exact (hR.translationCovariant X hX hf t hcen q (.inl hq)).2.2
  · obtain rfl : h = 1 := LatticeSymm.ext hp (funext hs) h0
    obtain rfl : Y = X := hY.trans (by rw [show (1 : LatticeSymm π.num).site = id from funext LatticeSymm.one_site, Finset.image_id])
    rw [PairOn.transport_eq_self π.liftSymm_one e q]
  · subst hY
    exact (hR.isometryCovariant X hX h hs hcen (.inr h0) q hr (.inl hq)).2.2

variable {S : SeqDom} {π ρ : CubeGrid (SequenceAverages.N0 S)} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ}

/-- **The restriction of a pair which corresponds to `q` under a symmetry** is the transport of the restriction of `q`, up to the second entry at the bonds which
are not interior. -/
theorem pairRestrict_transport {X Y : Finset (Site (SequenceAverages.N0 S))} {g : LatticeSymm (SequenceAverages.N0 S)} (hs : ∀ μ, g.sign μ = true)
    (e : Y = X.image g.site) {W : Set (Site (SequenceAverages.N0 S))} (hW : (X : Set (Site (SequenceAverages.N0 S))) ⊆ W)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ = g.perm) {f : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S)} (hf : ∀ x, f x = g.site x)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q'.1 (σ μ) (f x) = q.1 μ x) (h2 : ∀ μ x, IsInteriorBond S W μ x → q'.2 (σ μ) (f x) = q.2 μ x) :
    (pairRestrict Y q').EqInner ((pairRestrict X q).transport g e) := by
  obtain rfl : f = g.site := funext hf
  subst hσ
  have hb : ∀ b : Fin 4 × Site (SequenceAverages.N0 S), g.perm (g.preBond b).1 = b.1 ∧ g.site (g.preBond b).2 = b.2 := fun b =>
    ⟨by rw [LatticeSymm.preBond_fst, Equiv.apply_symm_apply], (g.site_preBond_of_sign (hs _)).1⟩
  refine ⟨funext fun b => ?_, fun b hb' => ?_⟩
  · rw [PairOn.transport_U, ite_eq_left (hs _)]
    have hm := mem_bondsIn.1 (PairOn.preBondIn g e b).2
    have h3 := h1 _ _ (show (g.preBond b.1).2 ∈ bondsOf W (g.preBond b.1).1 from ⟨hW hm.1, hW hm.2⟩)
    have h4 := hb b.1
    rw [h4.1, h4.2] at h3
    exact h3
  · rw [PairOn.transport_J, ite_eq_left (hs _)]
    have hm : g.preBond b.1 ∈ innerBondsIn X := by
      have h5 : g.preBond b.1 = (g.perm.symm b.1.1, g.invSite b.1.2) := ite_eq_left (hs _)
      rw [h5]
      refine (PairOn.site_mem_innerBondsIn_iff (X := X) hs).1 ?_
      rw [Equiv.apply_symm_apply, LatticeSymm.site_invSite, ← e]
      exact hb'
    have h3 := h2 _ _ (isInteriorBond_of_mem_innerBondsIn hW hm)
    have h4 := hb b.1
    rw [h4.1, h4.2] at h3
    exact h3

/-- **The covariance of a term for pairs on the lattice** which correspond on a set containing `X^{∼w}`. -/
theorem RTermFamily.IsBounded.onPairs_transport (hR : R.IsBounded G 𝔘 ρ ϱ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {h : LatticeSymm π.num}
    (hh : h ∈ π.gridSymms ρ) {Y : Finset π.Idx} (hY : Y = X.image h.site) {W : Set (Site (SequenceAverages.N0 S))} (hW : (R.sites X : Set (Site (SequenceAverages.N0 S))) ⊆ W)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ = h.perm) {f : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S)} (hf : ∀ x, f x = (π.liftSymm h).site x)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hq : q ∈ R.pairSet X)
    (hc : h.perm = 1 ∧ (FitsHalfTorus (R.sites X) ∨ h.shift = 0) ∨ h.shift = 0 ∧ IsRealPair G q)
    (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q'.1 (σ μ) (f x) = q.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S W μ x → q'.2 (σ μ) (f x) = q.2 μ x) : R.onPairs Y q' = R.onPairs X q := by
  have hYd : Y ∈ Cubes.domains π.num := Cubes.mem_domains.2 (hY ▸ (h.cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
  have e : R.sites Y = (R.sites X).image (π.liftSymm h).site := hY ▸ R.sites_image h X
  have hE := pairRestrict_transport (CubeGrid.mem_gridSymms.1 hh).1 e hW hσ hf h1 h2
  exact (hR.interior_local Y hYd _ _ hE).2.trans (hR.transport hX hh hY e hq (hc.imp_right fun hr => ⟨hr.1, fun _ => ⟨hr.2.cfg _ _, hr.2.second _ _⟩⟩))

/-- The refinement of a symmetry without shift has no shift. -/
theorem CubeGrid.refineSymm_shift_eq_zero {n : ℕ} [NeZero n] {g g' : CubeGrid n} {h : LatticeSymm g'.num} (h0 : h.shift = 0) :
    (CubeGrid.refineSymm g g' h).shift = 0 := by
  have e : ∀ π : CubeGrid n, π.centre 0 = 0 := fun π => funext fun _ => blockCtr_zero
  rw [CubeGrid.refineSymm_shift, h0, e, ← e g, CubeGrid.cubeOf_centre]

/-- A symmetry which preserves a grid `ρ` preserves the grids which `ρ` refines. -/
theorem CubeGrid.refineSymm_mem {n : ℕ} [NeZero n] {g g' ρ r : CubeGrid n} {h : LatticeSymm g'.num} (hh : h ∈ g'.gridSymms ρ) (hd : g.side ∣ g'.side)
    (hr : r.side ∣ ρ.side) : CubeGrid.refineSymm g g' h ∈ g.gridSymms r := by
  obtain ⟨hs, h', e⟩ := hh
  exact ⟨hs, CubeGrid.refineSymm r ρ h', by rw [CubeGrid.liftSymm_refineSymm _ hr, CubeGrid.liftSymm_refineSymm _ hd, e]⟩

end WilsonLoop

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (FinerIdx IsRealPair PairsCorr CubeGrid LatticeSymm FitsHalfTorus stepGrid ef_mem_gset_iff gset_enlarge_subset cubeOf_map
  exists_map_eq_of_cubeOf centre_eq_refSite MoveNums side_dvd)

/-- **The cubes under the restriction of an isometry**: the image of a cube of `π_i` is its image under the isometry of the lattice of the cubes. -/
theorem cubeφ_eq_site {S : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S n X) (hnk : n + 1 ≤ S.k) {i : ℕ} (hi : i ≤ n + 1)
    (hiS : i ≤ S.k) {h : LatticeSymm (stepGrid S hiS).num} (hτ : ∀ x, τ.map x = ((stepGrid S hiS).liftSymm h).site x) {c : (scaleGrid S i).Idx}
    (hc : c ∈ cubeS S X i) : cubeφ τ i c = h.site c := by
  have h1 : (stepGrid S hiS).centre (cubeφ τ i c) = ((stepGrid S hiS).liftSymm h).site ((stepGrid S hiS).centre c) :=
    (centre_eq_refSite S hiS (cubeφ τ i c)).trans ((ref_cubeφ τ rfl rfl rfl hnk hi hc).trans ((hτ _).trans
      (congrArg ((stepGrid S hiS).liftSymm h).site (centre_eq_refSite S hiS c).symm)))
  exact CubeGrid.centre_injective (h1.trans (CubeGrid.centre_site h c).symm)

/-- The sites of the cubes of `Y` lie in `W`, if `Y^{∼3}` does. -/
theorem mem_gfine_of_coarse {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {W : Finset (scaleGrid S (n + 1)).Idx} {Y : Finset (scaleGrid S n).Idx}
    (hY : coarseSet S hj Y ⊆ W) {x : Site (SequenceAverages.N0 S)} (hx : (stepGrid S (Nat.le_of_succ_le hj)).cubeOf x ∈ Y) : x ∈ gfine S (n + 1) W :=
  gset_mono hY (gset_enlarge_subset hj _ (gset_mono (WilsonLoop.Cubes.subset_enlargeIter 3 Y) ((ef_mem_gset_iff (Nat.le_of_succ_le hj)).2 hx)))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

namespace StepMap

section General

variable (m : StepMap X X' 𝒱 W)

/-- **The sets `Y'` with `Y'^{∼3} ⊂ τ(W)` are the images of sets `Y` with `Y^{∼3} ⊂ W`.** -/
theorem exists_coarse_preimage {Y' : Finset (scaleGrid 𝒢'.S n).Idx} (hY' : coarseSet 𝒢'.S 𝒢'.step.lt_k Y' ⊆ m.im W) :
    ∃ Y : Finset (scaleGrid 𝒢.S n).Idx, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ W ∧ Y.image (m.D.φ n) = Y' := by
  have h3 := tilde3_sub (hj := 𝒢'.step.lt_k) hY'
  have h := m.D.isoN.symm
  have h1 := (Contracted.Grid.subset_tilde _).trans h3
  have h2 := (Contracted.Grid.subset_tilde _).trans h1
  refine ⟨Y'.image (m.D.ψ n), fun C hC => ?_, h.image_image ((Contracted.Grid.subset_tilde _).trans h2)⟩
  unfold coarseSet prime at hC
  rw [h.tilde_image h2, h.tilde_image h1, h.tilde_image h3] at hC
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
  exact (Finset.mem_filter.1 (h.image_sub h3 hc)).2

/-- **The domains of the terms whose neighbourhood lies in `τ(W)` are images of domains** whose neighbourhood lies in `W`. -/
theorem exists_finerMap_eq (i' : FinerIdx 𝒢'.step.lt_k.le) (hi' : coarseSet 𝒢'.S 𝒢'.step.lt_k i'.hat ⊆ m.im W) :
    ∃ i : FinerIdx 𝒢.step.lt_k.le, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W ∧ i.map m.τ = i' ∧
      (WilsonLoop.Cubes.IsConn i'.2 → WilsonLoop.Cubes.IsConn i.2) := by
  obtain ⟨Y, hY, hYe⟩ := m.exists_coarse_preimage hi'
  obtain ⟨a, A'⟩ := i'
  have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.1 a.2
  have hk := StepGrid.k_same 𝒢 𝒢'
  have hL := StepGrid.L_same 𝒢 𝒢'
  have hM := StepGrid.mM_same 𝒢 𝒢'
  have key : ∀ c' ∈ A', ∃ c ∈ cubeS 𝒢.S (gfine 𝒢.S (n + 1) W) a, cubeφ m.τ a c = c' ∧
      CubeGrid.parent (FinerIdx.grid 𝒢.step.lt_k.le a) (stepGrid 𝒢.S 𝒢.step.lt_k.le) c ∈ Y := by
    intro c' hc'
    have h1 : CubeGrid.parent (FinerIdx.grid 𝒢'.step.lt_k.le a) (stepGrid 𝒢'.S 𝒢'.step.lt_k.le) c' ∈ Y.image (m.D.φ n) :=
      hYe ▸ CubeGrid.mem_cover.2 ⟨c', hc', rfl⟩
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h1
    obtain ⟨x, hxp, hxy⟩ := exists_map_eq_of_cubeOf m.τ hk hL hM 𝒢.step.lt_k 𝒢.wide 𝒢'.wide (Nat.le_succ n) 𝒢.step.lt_k.le 𝒢'.step.lt_k.le (c := p)
      (fun x hx => mem_gfine_of_coarse 𝒢.step.lt_k hY (hx.symm ▸ hp)) (y := (FinerIdx.grid 𝒢'.step.lt_k.le a).centre c')
      ((CubeGrid.cubeOf_centre_eq_parent (side_dvd (hn := 𝒢'.step.lt_k.le) a) c').trans hpe.symm)
    have hpar : CubeGrid.parent (FinerIdx.grid 𝒢.step.lt_k.le a) (stepGrid 𝒢.S 𝒢.step.lt_k.le) ((FinerIdx.grid 𝒢.step.lt_k.le a).cubeOf x) = p :=
      (CubeGrid.parent_cubeOf (side_dvd (hn := 𝒢.step.lt_k.le) a) x).trans hxp
    have hcS : (FinerIdx.grid 𝒢.step.lt_k.le a).cubeOf x ∈ cubeS 𝒢.S (gfine 𝒢.S (n + 1) W) a := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.mem_of_eq_of_mem (centre_eq_refSite 𝒢.S (ha.trans 𝒢.step.lt_k.le) _).symm ?_⟩
      refine mem_gfine_of_coarse 𝒢.step.lt_k hY ?_
      rw [CubeGrid.cubeOf_centre_eq_parent (side_dvd (hn := 𝒢.step.lt_k.le) a), hpar]
      exact hp
    refine ⟨_, hcS, ?_, hpar.symm ▸ hp⟩
    have h2 := (cubeOf_map m.τ hk hL hM 𝒢.step.lt_k (ha.trans (Nat.le_succ n)) (ha.trans 𝒢.step.lt_k.le) (ha.trans 𝒢'.step.lt_k.le)
      (mem_gfine_of_coarse 𝒢.step.lt_k hY (hxp.symm ▸ hp)) hcS).2 rfl
    rw [hxy] at h2
    exact h2.symm.trans (CubeGrid.cubeOf_centre c')
  set A : Finset (scaleGrid 𝒢.S a).Idx := (cubeS 𝒢.S (gfine 𝒢.S (n + 1) W) a).filter fun c =>
    cubeφ m.τ a c ∈ A' ∧ CubeGrid.parent (FinerIdx.grid 𝒢.step.lt_k.le a) (stepGrid 𝒢.S 𝒢.step.lt_k.le) c ∈ Y with hA
  have himg : A.image (cubeφ m.τ a) = A' := by
    ext c'
    constructor
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hc).2.1
    · intro h
      obtain ⟨c, hc, rfl, hcY⟩ := key c' h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hc, h, hcY⟩)
  refine ⟨⟨a, A⟩, (coarseSet_mono fun Q hQ => ?_).trans hY, Sigma.ext rfl (heq_of_eq himg), fun hc => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := CubeGrid.mem_cover.1 hQ
    exact (Finset.mem_filter.1 hc).2.2
  · have h1 : (scaleGrid 𝒢'.S a).Conn (A.image (cubeφ m.τ a)) := himg.symm ▸ hc
    exact ((m.D.iso (ha.trans (Nat.le_succ n))).conn_iff (Finset.filter_subset _ _)).1 h1

end General

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ t : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The terms of the operation correspond under a translation or a permutation** which preserves the grid `ρ' = 𝗋_{n+1}`, whose side is a multiple of the sides
of the grids `𝗋_j`, for a translation on a set which fits in half the torus; the scales `j` of the terms are given, and all the domains of these scales have a
term. -/
theorem inputCorr_symm (m : StepMap X X 𝒱 W) (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ) (hs : X.StepSource O t Bb cΓ)
    (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb t ϱ) {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)} {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}
    (hh : h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ') (hσ : m.τ.σ = h.perm) (hτ : ∀ x, m.τ.map x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x)
    (hside : P.side ∣ ρ'.side) (hT : ∀ i ∈ P.T, ∀ Y, WilsonLoop.Cubes.IsConn Y → (⟨i.1, Y⟩ : FinerIdx 𝒢.step.lt_k.le) ∈ P.T)
    (hc : h.perm = 1 ∧ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) ∨ h.shift = 0) :
    m.InputCorr (FluctStep.createdInput P hs ν') (FluctStep.createdInput P hs ν') := by
  have hd : ∀ a : Fin (n + 1), (FinerIdx.grid 𝒢.step.lt_k.le a).side ∣ (stepGrid 𝒢.S 𝒢.step.lt_k).side := fun a =>
    pow_dvd_pow _ (Nat.add_le_add_left a.2.le _)
  have hnear : ∀ i : FinerIdx 𝒢.step.lt_k.le, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ gfine 𝒢.S (n + 1) W :=
    fun i hi x hx => gset_mono hi (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))
  have himg : ∀ i : FinerIdx 𝒢.step.lt_k.le, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → i.2.image (cubeφ m.τ i.1) =
      i.2.image (CubeGrid.refineSymm (FinerIdx.grid 𝒢.step.lt_k.le i.1) (stepGrid 𝒢.S 𝒢.step.lt_k) h).site := fun i hi =>
    Finset.image_congr fun c hc => cubeφ_eq_site m.τ 𝒢.step.lt_k i.1.2.le _ (fun x => by rw [CubeGrid.liftSymm_refineSymm _ (hd i.1)]; exact hτ x)
      (FinerIdx.subset_cubeS (hnear i hi) hc)
  refine ⟨rfl, rfl, fun i hi hiW => ?_, fun i' hi' hiW => ?_, fun i hi hiW q hq q' hq' hor hqq => ?_⟩
  · refine hT i hi _ ?_
    refine (iff_of_eq (congrArg WilsonLoop.Cubes.IsConn (himg i hiW))).2 ?_
    exact ((CubeGrid.refineSymm (FinerIdx.grid 𝒢.step.lt_k.le i.1) (stepGrid 𝒢.S 𝒢.step.lt_k) h).cubeMap.isConn_image (Finset.subset_univ _)).2
      (WilsonLoop.Cubes.mem_domains.1 (P.mem i hi).1)
  · obtain ⟨i, h1, h2, h3⟩ := m.exists_finerMap_eq i' hiW
    refine ⟨i, ?_, h1, h2⟩
    subst h2
    exact hT _ hi' i.2 (h3 (WilsonLoop.Cubes.mem_domains.1 (P.mem _ hi').1))
  · obtain ⟨𝔘, r, hR, hr⟩ := P.bounded i hi
    have hfit : FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) → FitsHalfTorus ((P.R i.1).sites i.2) := fun hf =>
      hf.mono fun x hx => CubeGrid.mem_unionSites.2 ((ef_mem_gset_iff 𝒢.step.lt_k).1 (hnear i hiW x (i.dom_subset_natural (hR.sites_subset hx))))
    refine hR.onPairs_transport (P.mem i hi).1 (CubeGrid.refineSymm_mem hh (hd i.1) (hr.trans hside)) (himg i hiW) hR.sites_subset hσ
      (fun x => by rw [CubeGrid.liftSymm_refineSymm _ (hd i.1)]; exact hτ x) hq ?_ hqq.1 hqq.2
    rcases hc with ⟨h1, h2⟩ | h1
    · exact .inl ⟨h1, .inl (hfit h2)⟩
    · have h0 := CubeGrid.refineSymm_shift_eq_zero (g := FinerIdx.grid 𝒢.step.lt_k.le i.1) h1
      rcases hor with h2 | h2
      · exact .inl ⟨hσ.symm.trans h2, .inr h0⟩
      · exact .inr ⟨h0, h2⟩

end StepMap

variable (X 𝒱) in
/-- **The classes of the arguments of the old terms are carried by the maps of the step which are given by the symmetries** of the grid of the cubes which preserve a
grid `𝗋`: by the coordinate permutations, and by the translations of a set which fits in half the torus. -/
def FluctStep.ArgsSymmetric (ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)) : Prop :=
  ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X 𝒱 W) {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' →
    m.τ.σ = h.perm → (∀ x, m.τ.map x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x) →
    h.shift = 0 ∨ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) → ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ W →
      ∀ (q : RetainedSmallField.PairOn (N := N) 𝒢.S (X.gs Z)) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N), PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U → ArgsCarried 𝒞 m.τ (X.gs (m.im Z)) q U

end WalkFamilies
end CoreLean

end
