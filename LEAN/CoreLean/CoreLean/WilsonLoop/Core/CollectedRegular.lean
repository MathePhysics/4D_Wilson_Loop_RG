module

public import CoreLean.WilsonLoop.Core.CollectedBound
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.RegularTermsLink

@[expose] public section

/-!
# The collected family is a family of the second kind

Core (`BALABAN_CORE.tex`), `lem:collected-terms`(ii), (iv), (v) in the notation of the class of densities: the collected family
`eq:collected-terms` has the properties `def:derived-terms`(i), (ii), (iii), (v), (vi) on every class `𝔓` of pairs on whose restrictions the terms
`𝐑(X, ·)`, `X^{(D)} = X̂`, are defined.

* `CubeSystem.contractIter_image_site`: `(rX)^{(D)} = r(X^{(D)})` for the symmetries `r` of the coarser grid.
* `CubeSystem.collectedFrom_image_site`: the domains collected into `rX̂` are the images of those collected into `X̂`.
* `RTermFamily.IsBounded.collectedFamily_isRegularAlong`: the properties.

The invariance under the reflections is not a property of the terms but of their sum (`lem:collected-terms`(iii)).
-/

open Finset
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- The contraction commutes with the symmetries of the coarser grid. -/
theorem meet_image_site (h : LatticeSymm G.num) (hd : g.side ∣ G.side) (X : Finset g.Idx) :
    meet g G (X.image (refineSymm g G h).site) = (meet g G X).image h.site := by
  rw [meet_eq_cover_enlarge, meet_eq_cover_enlarge, enlarge_image_site]
  ext Q
  simp only [mem_cover, mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, (parent_refineSymm_site h hd c).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, parent_refineSymm_site h hd c⟩

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ}

/-- **`(rX)^{(D)} = r(X^{(D)})`** (`lem:collected-terms`(iv), (v)) for a symmetry `r` of the grid `π_{j+D}`, read on the grid `π_j`. -/
theorem contractIter_image_site {D : ℕ} (h : j + D ≤ C.k) (r : LatticeSymm (C.pi (j + D) h).num) (X : Finset (C.pi j (by omega)).Idx) :
    C.contractIter j D h (X.image (CubeGrid.refineSymm (C.pi j (by omega)) (C.pi (j + D) h) r).site) = (C.contractIter j D h X).image r.site := by
  induction D with
  | zero => rw [contractIter_zero, contractIter_zero]; exact congrArg (fun s => X.image (LatticeSymm.site s)) (CubeGrid.refineSymm_self r)
  | succ D ih =>
    have h1 := ih (by omega) (CubeGrid.refineSymm (C.pi (j + D) (by omega)) (C.pi (j + (D + 1)) h) r)
    rw [CubeGrid.refineSymm_refineSymm r (C.pi_side_dvd_pi_of_le (by omega) _) (C.pi_side_dvd_pi_of_le (by omega) _)] at h1
    rw [contractIter_succ, h1]
    exact CubeGrid.meet_image_site r (C.pi_side_dvd_pi_of_le (by omega) _) _

theorem mem_collectedFrom {D : ℕ} {h : j + D ≤ C.k} {Xh : Finset (C.pi (j + D) h).Idx} {X : Finset (C.pi j (by omega)).Idx} :
    X ∈ C.collectedFrom j D h Xh ↔ IsConn X ∧ C.contractIter j D h X = Xh := by
  rw [collectedFrom, mem_filter, mem_domains]

/-- The image of a domain collected into `X̂` is collected into the image of `X̂`. -/
theorem image_site_mem_collectedFrom {D : ℕ} (h : j + D ≤ C.k) (r : LatticeSymm (C.pi (j + D) h).num) {Xh : Finset (C.pi (j + D) h).Idx}
    {X : Finset (C.pi j (by omega)).Idx} (hX : X ∈ C.collectedFrom j D h Xh) :
    X.image (CubeGrid.refineSymm (C.pi j (by omega)) (C.pi (j + D) h) r).site ∈ C.collectedFrom j D h (Xh.image r.site) := by
  obtain ⟨h1, h2⟩ := mem_collectedFrom.1 hX
  exact mem_collectedFrom.2 ⟨((CubeGrid.refineSymm _ _ r).cubeMap.isConn_image (subset_univ X)).2 h1, by rw [contractIter_image_site, h2]⟩

/-- **The domains collected into `rX̂`** are the images `rX` of the domains `X` collected into `X̂`. -/
theorem collectedFrom_image_site {D : ℕ} (h : j + D ≤ C.k) (r : LatticeSymm (C.pi (j + D) h).num) (Xh : Finset (C.pi (j + D) h).Idx) :
    C.collectedFrom j D h (Xh.image r.site) =
      (C.collectedFrom j D h Xh).image fun X => X.image (CubeGrid.refineSymm (C.pi j (by omega)) (C.pi (j + D) h) r).site := by
  ext Y
  refine ⟨fun hY => ?_, fun hY => ?_⟩
  · have h1 := image_site_mem_collectedFrom h r⁻¹ hY
    have h2 : (Xh.image r.site).image (r⁻¹).site = Xh := by
      rw [image_image, LatticeSymm.site_inv]; exact (image_congr fun x _ => r.invSite_site x).trans image_id
    rw [h2, CubeGrid.refineSymm_inv r (C.pi_side_dvd_pi_of_le (by omega) _)] at h1
    refine mem_image.2 ⟨_, h1, ?_⟩
    rw [image_image, LatticeSymm.site_inv]
    exact (image_congr fun x _ => LatticeSymm.site_invSite _ x).trans image_id
  · obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
    exact image_site_mem_collectedFrom h r hX

end CubeSystem

variable {N : ℕ} {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} {G : GaugeGroup N}

/-- The transport commutes with the restrictions; the two symmetries are the lifts of one symmetry through two grids. -/
theorem PairOn.restrict_transport {n : ℕ} [NeZero n] {X Y X' Y' : Finset (Site n)} {r r' : LatticeSymm n} (e : r = r') (hY : Y = X.image r.site)
    (h : X' ⊆ X) (hY' : Y' = X'.image r'.site) (h' : Y' ⊆ Y) (q : PairOn N X) :
    (q.transport r hY).restrict h' = (q.restrict h).transport r' hY' := by
  subst e; rfl

/-- The restriction of a holomorphic family of pairs is a holomorphic family. -/
theorem PolydiscFamily.IsHolomorphic.restrict {n : ℕ} [NeZero n] {X Y : Finset (Site n)} (h : Y ⊆ X) {φ : PolydiscFamily (PairOn N X)}
    (hφ : φ.IsHolomorphic PairOn.toAmbient) : (φ.map (PairOn.restrict h)).IsHolomorphic PairOn.toAmbient :=
  DifferentiableOn.prodMk (differentiableOn_pi.2 fun b => differentiableOn_pi.1 hφ.fst ⟨b, bondsIn_mono h b.2⟩)
    (differentiableOn_pi.2 fun b => differentiableOn_pi.1 hφ.snd ⟨b, bondsIn_mono h b.2⟩)

/-- **The collected family is a family of regular terms on the pairs of a class `𝔓`** (`lem:collected-terms`(i), (ii), (iv), (v)), if the terms
`𝐑(X, ·)`, `X^{(D)} = X̂`, are defined at the restrictions of the pairs of `𝔓 X̂` to the sets `X^{∼w}`, if the side of the grid `𝗋_j` divides that of
`π_{j+D}` (`L^D ≥ MR_j`), and if `D ≥ 2` for the width `3`. -/
theorem RTermFamily.IsBounded.collectedFamily_isRegularAlong (hL : 28 ≤ C.L) {R : RTermFamily N (C.pi j hj)}
    {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid C.size} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) (hϱ : 0 ≤ ϱ)
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {D : ℕ} (hD : 1 ≤ D) (hD2 : R.width = 3 → 2 ≤ D) (h : j + D ≤ C.k)
    (hr : r.side ∣ (C.pi (j + D) h).side)
    {𝔒 : PairSetsOver N (C.pi (j + D) h)}
    (h𝔓 : ∀ Xh, IsConn Xh → ∀ q ∈ overPairs 𝔒 Xh, ∀ X ∈ C.collectedFrom j D h Xh, ∀ hs : R.sites X ⊆ (C.pi (j + D) h).unionSites Xh,
      q.restrict hs ∈ R.domain X) :
    (R.collectedFamily D h).IsRegularAlong G 𝔒 (2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ) (23 / 20 * κ) := by
  classical
  have hdvd : (C.pi j hj).side ∣ (C.pi (j + D) h).side := C.pi_side_dvd_pi_of_le (by omega) _
  -- the set of a term lies in the collected domain
  have hsub : ∀ {Xh X}, X ∈ C.collectedFrom j D h Xh → R.sites X ⊆ (C.pi (j + D) h).unionSites Xh := fun {Xh X} hX => by
    obtain ⟨-, h2⟩ := CubeSystem.mem_collectedFrom.1 hX
    rw [← h2]
    exact CubeSystem.unionSites_enlargeIter_subset_contractIter
      (hR.width_eq.imp_right fun h3 => ⟨h3.le, hD2 h3⟩) h X
  have hconn : ∀ {Xh X}, X ∈ C.collectedFrom j D h Xh → X ∈ domains (C.pi j hj).num := fun hX =>
    mem_domains.2 (CubeSystem.mem_collectedFrom.1 hX).1
  have hval : ∀ Xh q z, R.collectedFamily D h Xh q z = (((C.cells (j + D) h).pointsIn ((C.pi (j + D) h).unionSites Xh)).card : ℂ)⁻¹ *
      ∑ X ∈ C.collectedFrom j D h Xh, R.valueOn X q := fun _ _ _ => rfl
  -- the number of the points of the image of a domain
  have hcells : (C.cells (j + D) h).side ∣ (C.pi (j + D) h).side := ⟨C.L ^ C.eM, by
    show C.L ^ (C.eM + (j + D)) = C.L ^ (j + D) * _; rw [pow_add, mul_comm]⟩
  have hcard : ∀ (s : LatticeSymm (C.pi (j + D) h).num) Xh, ((C.cells (j + D) h).pointsIn ((C.pi (j + D) h).unionSites (Xh.image s.site))).card =
      ((C.cells (j + D) h).pointsIn ((C.pi (j + D) h).unionSites Xh)).card := fun s Xh => by
    rw [CubeGrid.card_pointsIn_unionSites hcells, CubeGrid.card_pointsIn_unionSites hcells, card_image_of_injective _ s.site_injective]
  -- the centres of the coarser grid are centres of the grid of the terms
  have hcen : ∀ U : (C.pi (j + D) h).Idx, (C.pi j hj).centre ((C.pi j hj).cubeOf ((C.pi (j + D) h).centre U)) ∈ Set.range r.centre := fun U => by
    rw [CubeGrid.centre_cubeOf_centre hdvd]
    exact ⟨_, CubeGrid.centre_cubeOf_centre hr U⟩
  refine ⟨fun Xh hXh z hz V => ?_, fun Xh hXh z hz q hq q' hq' he => ?_, fun Xh hXh z hz q hq hqr w hw hq' => ?_, fun Xh hXh z hz q hq => ?_,
    fun Xh hXh hfit U z hz z' hz' q V hqV hq' => ?_, fun σ Xh hXh z hz z' hz' q V hqV hqr hq' => ?_⟩
  · -- holomorphy
    have h1 : PairOn.HolomorphicAlong G Set.univ {q | (q, V) ∈ 𝔒 Xh} fun q => ∑ X ∈ C.collectedFrom j D h Xh, R.valueOn X q :=
      HolomorphicAlongFamilies.sum _ fun X hX φ _ hφ hmem => by
        have h2 := hR.holomorphicAlong X (hconn hX) (φ.map (PairOn.restrict (hsub hX))) (Set.mem_univ _) (hφ.restrict (hsub hX))
          fun w hw => ⟨h𝔓 Xh (mem_domains.1 hXh) _ ⟨V, (hmem hw).1⟩ X hX (hsub hX), (hmem hw).2.restrict (hsub hX)⟩
        exact h2.congr fun w _ => R.valueOn_eq (hsub hX) _
    exact h1.comp_differentiable (h := fun w => _ * w) (differentiable_id.const_mul _)
  · -- the interior bonds
    rw [hval, hval]
    refine congrArg _ (sum_congr rfl fun X hX => ?_)
    rw [R.valueOn_eq (hsub hX), R.valueOn_eq (hsub hX)]
    exact (hR.interior_local X (hconn hX) _ _ ⟨funext fun b => congrFun he.1 _, fun b hb => he.2 _ (innerBondsIn_mono (hsub hX) hb)⟩).2
  · -- gauge invariance
    show R.collectedFamily D h Xh (q.gauge w) z = R.collectedFamily D h Xh q z
    rw [hval, hval]
    refine congrArg _ (sum_congr rfl fun X hX => ?_)
    rw [R.valueOn_eq (hsub hX), R.valueOn_eq (hsub hX), PairOn.restrict_gauge]
    exact hR.gauge_invariant X (hconn hX) _ (h𝔓 Xh (mem_domains.1 hXh) q hq X hX (hsub hX)) (hqr.restrict _) w hw
  · -- the bound
    refine (R.norm_collectedFamily_le hL hR hϱ hκ hD h (mem_domains.1 hXh) (h𝔓 Xh (mem_domains.1 hXh) q hq) z).trans (le_of_eq ?_)
    rw [neg_mul]
  · -- the translations
    have e1 : U +ᵥ Xh = Xh.image (LatticeSymm.translation U).site := (LatticeSymm.image_translation_site U Xh).symm
    have e2 : ∀ X : Finset (C.pi j hj).Idx, X.image (CubeGrid.refineSymm (C.pi j hj) (C.pi (j + D) h) (LatticeSymm.translation U)).site =
        (C.pi j hj).cubeOf ((C.pi (j + D) h).centre U) +ᵥ X := fun X => LatticeSymm.image_translation_site _ X
    have hset : C.collectedFrom j D h (U +ᵥ Xh) = (C.collectedFrom j D h Xh).image
        fun X => (C.pi j hj).cubeOf ((C.pi (j + D) h).centre U) +ᵥ X := by
      rw [e1, CubeSystem.collectedFrom_image_site]
      exact image_congr fun X _ => e2 X
    have hcen' := CubeGrid.centre_cubeOf_centre hdvd U
    rw [hval, hval, hset, sum_image fun X _ Y _ hXY => vadd_left_cancel _ hXY]
    refine congrArg₂ _ (by rw [e1, hcard]) (sum_congr rfl fun X hX => ?_)
    have hX' : (C.pi j hj).cubeOf ((C.pi (j + D) h).centre U) +ᵥ X ∈ C.collectedFrom j D h (U +ᵥ Xh) := hset ▸ mem_image_of_mem _ hX
    rw [R.valueOn_eq (hsub hX), R.valueOn_eq (hsub hX')]
    have h1 := (hR.translationCovariant X (hconn hX) (hfit.mono (hsub hX)) ((C.pi j hj).cubeOf ((C.pi (j + D) h).centre U)) (hcen U)
      (q.restrict (hsub hX)) (.inl (h𝔓 Xh (mem_domains.1 hXh) q ⟨V, hqV⟩ X hX (hsub hX)))).2.2
    rw [← h1]
    congr 1
    ext b : 2 <;> simp only [PairOn.restrict_U, PairOn.restrict_J, PairOn.translate_U, PairOn.translate_J, hcen']
  · -- the permutations
    have e3 : CubeGrid.refineSymm (C.pi j hj) (C.pi (j + D) h) (LatticeSymm.coordPerm σ) = LatticeSymm.coordPerm σ := by
      refine (C.pi j hj).liftSymm_injective ?_
      rw [CubeGrid.liftSymm_refineSymm _ hdvd, CubeGrid.liftSymm_signedPerm, CubeGrid.liftSymm_signedPerm]
    have hset := CubeSystem.collectedFrom_image_site h (LatticeSymm.coordPerm σ) Xh
    rw [e3] at hset
    rw [hval, hval, hset, sum_image fun X _ Y _ hXY => image_injective (LatticeSymm.site_injective _) hXY]
    refine congrArg₂ _ (by rw [hcard]) (sum_congr rfl fun X hX => ?_)
    have hX' : X.image (LatticeSymm.coordPerm σ).site ∈ C.collectedFrom j D h (Xh.image (LatticeSymm.coordPerm σ).site) :=
      hset ▸ mem_image_of_mem _ hX
    rw [R.valueOn_eq (hsub hX), R.valueOn_eq (hsub hX')]
    have h1 := (hR.isometryCovariant X (hconn hX) (LatticeSymm.coordPerm σ) (fun _ => rfl)
      ⟨0, (funext fun _ => blockCtr_zero : r.centre 0 = 0).trans (funext fun _ => blockCtr_zero : (C.pi j hj).centre 0 = 0).symm⟩ (.inr rfl) (q.restrict (hsub hX)) (hqr.restrict _)
      (.inl (h𝔓 Xh (mem_domains.1 hXh) q ⟨V, hqV⟩ X hX (hsub hX)))).2.2
    exact (congrArg _ (PairOn.restrict_transport ((CubeGrid.liftSymm_signedPerm _ _).trans (CubeGrid.liftSymm_signedPerm _ _).symm) _ _ _ _ q)).trans h1

end CoreLean.WilsonLoop

end
