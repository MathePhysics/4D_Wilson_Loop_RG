module

public import CoreLean.WilsonLoop.Core.CollectedClass
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.Core.TorusCarried

@[expose] public section

/-!
# The Pairs of the Collected Terms on Two Tori

The set `𝒟_m` of the pairs at which the collected `𝐑`-terms are defined with their transports is carried by a small shift into a second torus, if the families of the
`𝐑`-terms agree on the small domains of the two tori. A transport on the second torus is a coordinate permutation and a translation; the permutation is an isometry of the
first torus, and the translation is added to the vector of the shift.

## Main Statements

* `exists_polymer_map`: a polymer whose enlargement lies in the image of a union of cubes is the image of a polymer.
* `LocalShift.ofIsometry`: the shift of the permuted set.
* `carriedBy_orbitPairs`, `carriedBy_collectedPairs`: **the pairs of the collected terms are carried**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The polymers -/

omit [NeZero N] in
/-- The operation `Y ↦ Y^{∼l}` under an isomorphism of sets of cubes. -/
theorem enlargeIter_image_iso {g g' : Contracted.Grid} [NeZero g.n] [NeZero g'.n] {φ : g.Idx → g'.Idx} {ψ : g'.Idx → g.Idx} {A : Finset g.Idx} {A' : Finset g'.Idx}
    (h : Contracted.Grid.IdxIso g g' φ ψ A A') (l : ℕ) {B : Finset g.Idx} (hB : Cubes.enlargeIter l B ⊆ A) :
    Cubes.enlargeIter l (B.image φ) = (Cubes.enlargeIter l B).image φ := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h1 : Cubes.enlargeIter l B ⊆ Cubes.enlargeIter (l + 1) B := by
      rw [Cubes.enlargeIter_succ]; exact Cubes.subset_enlarge _
    rw [Cubes.enlargeIter_succ, Cubes.enlargeIter_succ, ih (h1.trans hB)]
    rw [Cubes.enlargeIter_succ] at hB
    exact (Contracted.Grid.enlarge_eq_tilde (g := g') _).trans
      ((h.tilde_image ((Contracted.Grid.enlarge_eq_tilde (g := g) _).symm.subset.trans hB)).trans
        (congrArg (Finset.image φ) (Contracted.Grid.enlarge_eq_tilde (g := g) _).symm))

variable {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

omit [NeZero N] in
/-- **A polymer whose enlargement lies in the image of a union of cubes is the image of a polymer.** -/
theorem exists_polymer_map (τ : GridMap S S' n X₀) (hs : SameScales S S' n) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X') {j : ℕ} (hj : j ≤ n + 1) (hjS : j ≤ S.k) (hjS' : j ≤ S'.k)
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X) (l : ℕ) {B' : Finset (stepGrid S' hjS').Idx} (hB' : Cubes.IsConn B')
    (hBX : gset S' j (Cubes.enlargeIter l B') ⊆ X') :
    ∃ B : Finset (stepGrid S hjS).Idx, Cubes.IsConn B ∧ gset S j (Cubes.enlargeIter l B) ⊆ X ∧
      ((stepGrid S hjS).unionSites B).image τ.map = (stepGrid S' hjS').unionSites B' := by
  set A := scaleCubesIn S hjS X with hA
  have eA : gset S j A = X := gset_cubesIn hjS hX
  have hrA : ∀ c ∈ A, refSite (N := SequenceAverages.N0 S) S.L S.mM j c ∈ fineSet S X := fun c hc => by
    show S.ef _ ∈ X
    rw [← eA, ef_mem_gset_iff hjS, ← centre_eq_refSite S hjS c, CubeGrid.cubeOf_centre (g := stepGrid S hjS) c]
    exact hc
  have hAX : A ⊆ cubeS S X₀ j := fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hW (hrA c hc)⟩
  have hcube : ∀ x ∈ fineSet S X, (stepGrid S hjS).cubeOf x ∈ A := fun x hx => (ef_mem_gset_iff hjS).1 (eA.symm ▸ hx)
  have hmap : ∀ x ∈ fineSet S X, (stepGrid S' hjS').cubeOf (τ.map x) = cubeφ τ j ((stepGrid S hjS).cubeOf x) := fun x hx =>
    (cubeOf_map τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hj hjS hjS' (hW hx) (hAX (hcube x hx))).2 rfl
  have iso := cubeIso τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hs.wide hs.wide' hj
  have h0 : NeZero (scaleGrid S j).n := (scaleGrid S j).hn
  have h0' : NeZero (scaleGrid S' j).n := (scaleGrid S' j).hn
  -- every cube of the enlargement is the image of a cube of `X`
  have hpre : ∀ c' ∈ Cubes.enlargeIter l B', ∃ c ∈ A, cubeφ τ j c = c' := fun c' hc' => by
    have h1 : (stepGrid S' hjS').cubeOf ((stepGrid S' hjS').centre c') = c' := CubeGrid.cubeOf_centre (g := stepGrid S' hjS') c'
    have h2 : (stepGrid S' hjS').centre c' ∈ fineSet S' X' := hBX ((ef_mem_gset_iff hjS').2 (h1.symm ▸ hc'))
    obtain ⟨x, hx, hxe⟩ := hWW.ge h2
    exact ⟨_, hcube x hx, by rw [← hmap x hx, hxe, h1]⟩
  have hsub : Cubes.enlargeIter l B' ⊆ cubeS' (S' := S') τ j := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := hpre c' hc'
    exact iso.maps c (hAX hc)
  have hB0 : B' ⊆ Cubes.enlargeIter l B' := Cubes.subset_enlargeIter l B'
  have e1 : Cubes.enlargeIter l (B'.image (cubeψ τ j)) = (Cubes.enlargeIter l B').image (cubeψ τ j) := enlargeIter_image_iso iso.symm l hsub
  have hψA : ∀ c' ∈ Cubes.enlargeIter l B', cubeψ τ j c' ∈ A := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := hpre c' hc'
    rw [iso.li c (hAX hc)]; exact hc
  have hBA : B'.image (cubeψ τ j) ⊆ A := Finset.image_subset_iff.2 fun c' hc' => hψA c' (hB0 hc')
  refine ⟨B'.image (cubeψ τ j), (iso.symm.conn_iff (hB0.trans hsub)).2 hB', ?_, ?_⟩
  · have h1 : Cubes.enlargeIter l (B'.image (cubeψ τ j)) ⊆ A := e1.subset.trans (Finset.image_subset_iff.2 hψA)
    exact (gset_mono h1).trans eA.subset
  · have hφ : ∀ x ∈ fineSet S X, (stepGrid S hjS).cubeOf x ∈ B'.image (cubeψ τ j) ↔ (stepGrid S' hjS').cubeOf (τ.map x) ∈ B' := fun x hx => by
      rw [hmap x hx]
      constructor
      · intro h
        obtain ⟨c', hc', e⟩ := Finset.mem_image.1 h
        rw [← e, iso.ri c' (hsub (hB0 hc'))]; exact hc'
      · exact fun h => Finset.mem_image.2 ⟨_, h, iso.li _ (hAX (hcube x hx))⟩
    ext y
    rw [Finset.mem_image, CubeGrid.mem_unionSites]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := CubeGrid.mem_unionSites.1 hx
      exact (hφ x (eA.subset ((ef_mem_gset_iff hjS).2 (hBA h1)))).1 h1
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hWW.ge (show y ∈ fineSet S' X' from hBX ((ef_mem_gset_iff hjS').2 (hB0 hy)))
      exact ⟨x, CubeGrid.mem_unionSites.2 ((hφ x hx).2 hy), rfl⟩

/-! ### The shift of a permuted set -/

/-- **The shift of the set permuted by an isometry**: the coordinates of the lift and of the vector are permuted, and a translation of the second torus is added. -/
def _root_.CoreLean.GridMaps.GridMap.permShift (τ : GridMap S S' n X₀) (hτ : τ.isId = false) (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℤ) {d : ℕ} (hv : ∀ μ, (d : ℤ) ∣ τ.v μ)
    (hu : ∀ μ, (d : ℤ) ∣ u μ) (Y : Set (Site (SequenceAverages.N0 S))) (hY : ∀ z ∈ Y, (fun μ => z (p μ)) ∈ X₀) :
    LocalShift (SequenceAverages.N0 S) (SequenceAverages.N0 S') d Y where
  lift z ν := τ.lift (fun μ => z (p μ)) (p.symm ν)
  v ν := τ.v (p.symm ν) + u ν
  corner ν := τ.corner (p.symm ν)
  side := τ.side
  lift_spec z hz ν := by
    rw [τ.lift_spec hτ _ (hY z hz), Equiv.apply_symm_apply]
  lift_box z hz ν := τ.lift_box hτ _ (hY z hz) _
  side_lt := τ.side_lt hτ
  dvd ν := dvd_add (hv _) (hu ν)

theorem _root_.CoreLean.GridMaps.GridMap.permShift_map (τ : GridMap S S' n X₀) (hτ : τ.isId = false) (hσ : τ.σ = 1) (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℤ) {d : ℕ}
    (hv : ∀ μ, (d : ℤ) ∣ τ.v μ) (hu : ∀ μ, (d : ℤ) ∣ u μ) (Y : Set (Site (SequenceAverages.N0 S))) (hY : ∀ z ∈ Y, (fun μ => z (p μ)) ∈ X₀) {z : Site (SequenceAverages.N0 S)}
    (hz : z ∈ Y) (ν : Fin 4) :
    (τ.permShift hτ p u hv hu Y hY).map z ν = τ.map (fun μ => z (p μ)) (p.symm ν) + ((u ν : ℤ) : ZMod (SequenceAverages.N0 S')) := by
  have h1 := τ.map_spec hτ _ (hY z hz) (p.symm ν)
  rw [hσ, Equiv.Perm.one_apply] at h1
  rw [h1]
  show ((τ.lift (fun μ => z (p μ)) (p.symm ν) + (τ.v (p.symm ν) + u ν) : ℤ) : ZMod (SequenceAverages.N0 S')) = _
  push_cast
  ring

/-! ### The classes -/

/-- **The pairs at which the terms of a family are defined with their transports are carried**, if the families agree on the small domains. -/
theorem carriedBy_orbitPairs {τ : GridMap S S' n X₀} (hs : SameScales S S' n) (hτ : τ.isId = false) (hσ : τ.σ = 1) {i : ℕ} {hi : i ≤ S.k} {hi' : i ≤ S'.k}
    {R : RTermFamily N (stepGrid S hi)} {R' : RTermFamily N (stepGrid S' hi')} {r : CubeGrid (SequenceAverages.N0 S)} {r' : CubeGrid (SequenceAverages.N0 S')}
    (hr : r'.side = r.side) (hv : ∀ μ, (r.side : ℤ) ∣ τ.v μ) {𝔘 : (X : Finset (stepGrid S hi).Idx) → Set (PairOn N (R.sites X))} {ρ : CubeGrid (SequenceAverages.N0 S)}
    {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ ϱ κ) (hA : R.Agrees R' r.side) {m : ℕ} (him : i ≤ m) (hm : m ≤ n + 1) {W : Set (Tor (ellT S.L S.mT))} (hW : fineSet S W ⊆ X₀) :
    CarriedBy τ W m (orbitPairs (N := N) R r) (orbitPairs R' r') := by
  intro X hXW hX X' hX' hWW p hp p' hpp B' hB' hBX h hh hc Y' hY' e'
  have hXX := (preimage_mono hXW).trans hW
  obtain ⟨B, hB, hBs, hBB⟩ := exists_polymer_map τ hs hXX hWW (him.trans hm) hi hi' (isCubeUnion_of_le him (hm.trans hs.lt_k) hX.isCubeUnion) R'.width hB' hBX
  rw [hA.width] at hBs
  have hsX := sites_subset_fineSet (R := R) hBs
  -- the pullback of the second pair, at all bonds
  set P' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S') := (pairConfig S' p'.1, formValue S' X' p'.1.2) with hP'
  set P : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) := (fun μ x => P'.1 μ (τ.map x), fun μ x => P'.2 μ (τ.map x)) with hP
  have hB₁ : B ∈ Cubes.domains (stepGrid S hi).num := Cubes.mem_domains.2 hB
  have h0 : R.OrbitMem r B P := (hp B hB hBs).congr hR hB₁ hsX
    (fun μ x hx => by have := hpp.cfg μ x hx; rwa [hσ] at this) fun μ x hx => by have := hpp.form μ x hx; rwa [hσ] at this
  -- the permutation of the first torus
  obtain ⟨hsg, h₂, hh₂⟩ := hh
  let k : LatticeSymm (stepGrid S hi).num := ⟨h.perm, fun _ => true, 0⟩
  have hk : k ∈ (stepGrid S hi).gridSymms r := ⟨fun _ => rfl, ⟨h.perm, fun _ => true, 0⟩, by
    have e1 : r.centre 0 = 0 := funext fun _ => blockCtr_zero
    have e2 : (stepGrid S hi).centre 0 = 0 := funext fun _ => blockCtr_zero
    show (⟨h.perm, fun _ => true, r.centre 0⟩ : LatticeSymm _) = ⟨h.perm, fun _ => true, (stepGrid S hi).centre 0⟩
    rw [e1, e2]⟩
  have h3 := h0 k hk (.inl rfl) _ rfl (R.sites_image k B)
  have hks : ∀ x ν, ((stepGrid S hi).liftSymm k).site x ν = x (h.perm.symm ν) := fun x ν => by
    show (if true then (1 : ZMod _) else -1) * x (h.perm.symm ν) + blockCtr _ (0 : ZMod _) = _
    rw [blockCtr_zero, add_zero, ite_eq_left rfl, one_mul]
  have hhs : ∀ y ν, ((stepGrid S' hi').liftSymm h).site y ν = y (h.perm.symm ν) + r'.centre h₂.shift ν := fun y ν => by
    have e1 : ((stepGrid S' hi').liftSymm h).shift = r'.centre h₂.shift := (congrArg LatticeSymm.shift hh₂).symm
    show (if h.sign (h.perm.symm ν) then (1 : ZMod _) else -1) * y (h.perm.symm ν) + ((stepGrid S' hi').liftSymm h).shift ν = _
    rw [e1, hsg, ite_eq_left rfl, one_mul]
  have hYX₀ : ∀ z ∈ (R.sites (B.image k.site) : Set (Site (SequenceAverages.N0 S))), (fun μ => z (h.perm μ)) ∈ X₀ := fun z hz => by
    rw [R.sites_image k B] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have e1 : (fun μ => ((stepGrid S hi).liftSymm k).site x (h.perm μ)) = x := funext fun μ => (hks x _).trans (congrArg x (h.perm.symm_apply_apply μ))
    rw [e1]; exact hXX (hsX hx)
  let L := τ.permShift hτ h.perm (fun ν => ((r'.side * (h₂.shift ν).val : ℕ) : ℤ)) hv (fun μ => by rw [← hr]; exact Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)) _ hYX₀
  have hL : ∀ x ∈ R.sites B, L.map (((stepGrid S hi).liftSymm k).site x) = ((stepGrid S' hi').liftSymm h).site (τ.map x) := fun x hx => funext fun ν => by
    have hz : ((stepGrid S hi).liftSymm k).site x ∈ (R.sites (B.image k.site) : Set (Site (SequenceAverages.N0 S))) := by
      rw [R.sites_image k B]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
    have e1 : (fun μ => ((stepGrid S hi).liftSymm k).site x (h.perm μ)) = x := funext fun μ => (hks x _).trans (congrArg x (h.perm.symm_apply_apply μ))
    refine (τ.permShift_map hτ hσ h.perm _ hv _ _ hYX₀ hz ν).trans ?_
    rw [e1, hhs, Int.cast_natCast]
    rfl
  have hYd : B.image k.site ∈ Cubes.domains (stepGrid S hi).num := Cubes.mem_domains.2 ((k.cubeMap.isConn_image (Finset.subset_univ B)).2 hB)
  have hYd' : Y' ∈ Cubes.domains (stepGrid S' hi').num := Cubes.mem_domains.2 (hY' ▸ (h.cubeMap.isConn_image (Finset.subset_univ B')).2 hB')
  have himg : ((stepGrid S hi).unionSites (B.image k.site)).image L.map = (stepGrid S' hi').unionSites Y' := by
    have e1 : (stepGrid S' hi').unionSites Y' = ((stepGrid S' hi').unionSites B').image ((stepGrid S' hi').liftSymm h).site :=
      (congrArg _ hY').trans (CubeGrid.unionSites_image_site h B')
    rw [e1, CubeGrid.unionSites_image_site, ← hBB, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x hx => hL x (CubeGrid.unionSites_mono (Cubes.subset_enlargeIter _ _) hx)
  refine ((hA.agree _ hYd _ hYd' L himg _ _ ?_).1).1 h3
  intro μ z hz hz'
  -- the preimages of corresponding bonds correspond
  have hzB : z ∈ (R.sites B).image ((stepGrid S hi).liftSymm k).site := R.sites_image k B ▸ (mem_bondsIn.1 hz).1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hzB
  have e1 : ((stepGrid S hi).liftSymm k).preBond (μ, ((stepGrid S hi).liftSymm k).site x) = (h.perm.symm μ, x) := by
    unfold LatticeSymm.preBond
    refine (ite_eq_left (show ((stepGrid S hi).liftSymm k).sign _ = true from rfl)).trans (Prod.ext rfl ?_)
    exact LatticeSymm.invSite_site _ x
  have e2 : ((stepGrid S' hi').liftSymm h).preBond (μ, L.map (((stepGrid S hi).liftSymm k).site x)) = (h.perm.symm μ, τ.map x) := by
    unfold LatticeSymm.preBond
    refine (ite_eq_left (show ((stepGrid S' hi').liftSymm h).sign _ = true from hsg _)).trans (Prod.ext rfl ?_)
    exact (congrArg _ (hL x hx)).trans (LatticeSymm.invSite_site _ _)
  constructor
  · refine ((PairOn.transport_U _ _).trans (ite_eq_left (show ((stepGrid S' hi').liftSymm h).sign _ = true from hsg _))).trans
      (Eq.trans ?_ ((PairOn.transport_U _ _).trans (ite_eq_left (show ((stepGrid S hi).liftSymm k).sign _ = true from rfl))).symm)
    show P'.1 (((stepGrid S' hi').liftSymm h).preBond _).1 (((stepGrid S' hi').liftSymm h).preBond _).2 =
      P.1 (((stepGrid S hi).liftSymm k).preBond _).1 (((stepGrid S hi).liftSymm k).preBond _).2
    rw [e1, e2]
  · refine ((PairOn.transport_J _ _).trans (ite_eq_left (show ((stepGrid S' hi').liftSymm h).sign _ = true from hsg _))).trans
      (Eq.trans ?_ ((PairOn.transport_J _ _).trans (ite_eq_left (show ((stepGrid S hi).liftSymm k).sign _ = true from rfl))).symm)
    show P'.2 (((stepGrid S' hi').liftSymm h).preBond _).1 (((stepGrid S' hi').liftSymm h).preBond _).2 =
      P.2 (((stepGrid S hi).liftSymm k).preBond _).1 (((stepGrid S hi).liftSymm k).preBond _).2
    rw [e1, e2]

/-- **The pairs of all the families collected at a scale are carried.** -/
theorem carriedBy_collectedPairs {τ : GridMap S S' n X₀} (hs : SameScales S S' n) (hτ : τ.isId = false) (hσ : τ.σ = 1)
    {R : ∀ i (hi : i ≤ S.k), RTermFamily N (stepGrid S hi)} {R' : ∀ i (hi : i ≤ S'.k), RTermFamily N (stepGrid S' hi)}
    {r : ∀ i, i ≤ S.k → CubeGrid (SequenceAverages.N0 S)} {r' : ∀ i, i ≤ S'.k → CubeGrid (SequenceAverages.N0 S')} {I : ℕ → ℕ → Prop} {m : ℕ} (hm : m ≤ n + 1)
    (hI : ∀ i, I m i → i ≤ m) {W : Set (Tor (ellT S.L S.mT))} (hW : fineSet S W ⊆ X₀)
    (h : ∀ i (hi : i ≤ S.k) (hi' : i ≤ S'.k), I m i → (r' i hi').side = (r i hi).side ∧ (∀ μ, ((r i hi).side : ℤ) ∣ τ.v μ) ∧ (R i hi).Agrees (R' i hi') (r i hi).side ∧
      ∃ 𝔘 ρ ϱ κ, (R i hi).IsBounded G 𝔘 ρ ϱ κ) : CarriedBy τ W m (collectedPairs R r I m) (collectedPairs R' r' I m) := by
  intro X hXW hX X' hX' hWW p hp p' hpp i hi' hIi
  have hi : i ≤ S.k := hs.k_eq ▸ hi'
  obtain ⟨h1, h2, h3, 𝔘, ρ, ϱ, κ, h4⟩ := h i hi hi' hIi
  exact carriedBy_orbitPairs hs hτ hσ h1 h2 h4 h3 (hI i hIi) hm hW X hXW hX X' hX' hWW p (hp i hi hIi) p' hpp

end CoreLean.WilsonLoop

end
