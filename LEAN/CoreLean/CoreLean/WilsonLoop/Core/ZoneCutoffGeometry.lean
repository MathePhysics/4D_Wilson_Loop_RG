module

public import CoreLean.WilsonLoop.Core.GluedFamilyTwist

/-!
# The margins of the two transitions

Core `prop:third-pair` and `prop:membership-chain`. With `a = L^h` in lattice units
the cut-off of the forms is one up to radius `r + 4a` and zero beyond `t - 4a`.
The change of gauge starts at `t` and ends at least `4a` before the end of the zone.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

variable {C : CubeSystem} {h w r t p j : ℕ} {W Y X : Finset (Site C.size)}
  {χ θ : Site C.size → ℝ}

/-- The two transitions fit with four units to spare on either side and between them. -/
structure ZoneBand (C : CubeSystem) (h w r t p : ℕ) (W : Finset (Site C.size))
    (θ χ : Site C.size → ℝ) : Prop where
  inner : ZoneCutoff C.toScales h (r + 4 * C.L ^ h) p W θ
  outer : ZoneCutoff C.toScales h t p W χ
  gap : r + 4 * C.L ^ h + 2 * (p * C.L ^ h) + 4 * C.L ^ h ≤ t
  last : t + 2 * (p * C.L ^ h) + 4 * C.L ^ h ≤ r + w * C.L ^ h

/-- For `r = 5 M_c L^h`, `w = M_c`, this gives the two cut-offs inside the prescribed annulus.
The half-width `p` is at least `w / 12`. -/
theorem exists_zoneBand (C : CubeSystem) (h r : ℕ) (hw : 24 ≤ w) (W : Finset (Site C.size)) :
    ∃ t p θ χ, w ≤ 12 * p ∧ ZoneBand C h w r t p W θ χ := by
  have hp : 2 ≤ w / 8 := by omega
  obtain ⟨θ, χ, hθ, hχ, -⟩ := exists_zoneCutoffs C.toScales h (r + 4 * C.L ^ h)
    (4 * C.L ^ h) hp W
  refine ⟨r + 4 * C.L ^ h + 2 * (w / 8 * C.L ^ h) + 4 * C.L ^ h, w / 8, θ, χ,
    by omega, hθ, hχ, le_rfl, ?_⟩
  have he := Nat.mul_le_mul_right (C.L ^ h) (show 12 + 4 * (w / 8) ≤ w by omega)
  rw [add_mul, mul_assoc] at he
  omega

private theorem zoneExpand {n a b c : ℕ} [NeZero n] {A : Finset (Site n)} {x y : Site n}
    (hx : x ∈ siteNbhd A a) (hy : dinf y x ≤ b) (h : a + b ≤ c) : y ∈ siteNbhd A c :=
  siteNbhd_mono (Finset.Subset.refl _) h
    (siteNbhd_siteNbhd_subset A a b (mem_siteNbhd.2 ⟨x,hx,hy⟩))

/-- The geometric conditions for joining the forms, with the given domains cut down to `Y`, which contains `X`
and, for the sites of `X` near the transition, the sites within the distance `L^i + 2`. Elsewhere only the sites of `X` are read.
At scales above `h` the layer is required to stay on one side of the transition. -/
theorem ZoneBand.zoneCover (H : ZoneBand C h w r t p W θ χ)
    {Ω : ℕ → Finset (Site C.size)} (hY : X ⊆ Y ∧ ∀ x ∈ X, x ∈ siteNbhd W t → ∀ i ≤ j, i ≤ h → x ∈ layerOf Ω j X i → siteNbhd {x} (C.L ^ i + 2) ⊆ Y)
    (hfar : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i → h < i →
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∈ siteNbhd W (r + 4 * C.L ^ h)) ∨
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∉ siteNbhd W t)) :
    let I := Y ∩ siteNbhd W t
    let O := Y \ siteNbhd W r
    (∀ x ∈ O, x ∈ I → x ∈ O ∩ siteNbhd W (r + w * C.L ^ h) ∧ χ x = 1) ∧
    (∀ x ∈ X, θ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ I) ∧
    (∀ x ∈ X, θ x ≠ 1 → siteNbhd {x} 2 ∩ X ⊆ O) ∧
    ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i →
      ((∀ z, d1 x z ≤ C.L ^ i → θ z = 1) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ I) ∨
      ((∀ z, d1 x z ≤ C.L ^ i → θ z = 0) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ O) ∨
      (i ≤ h ∧ siteNbhd {x} (C.L ^ i + 2) ⊆ I ∩ O) := by
  intro I O
  have ha : 0 < C.L ^ h := pow_pos C.L_pos _
  have hg := H.gap
  have hl := H.last
  have nb {x y : Site C.size} {b : ℕ} (hy : y ∈ siteNbhd {x} b) : dinf y x ≤ b := by
    obtain ⟨z,hz,hd⟩ := mem_siteNbhd.1 hy
    rwa [Finset.mem_singleton.1 hz] at hd
  have inside {z y : Site C.size} (hz : θ z ≠ 0) (hy : y ∈ Y) (hd : dinf y z ≤ 4 * C.L ^ h) :
      y ∈ I := by
    have hm : z ∈ siteNbhd W (r + 4 * C.L ^ h + 2 * (p * C.L ^ h)) :=
      Classical.byContradiction fun hn ↦ hz (H.inner.eq_zero _ hn)
    exact Finset.mem_inter.2 ⟨hy, zoneExpand hm hd hg⟩
  have outside {z y : Site C.size} (hz : θ z ≠ 1) (hy : y ∈ Y) (hd : dinf y z ≤ 4 * C.L ^ h) :
      y ∈ O := by
    rw [dinf_comm] at hd
    exact Finset.mem_sdiff.2 ⟨hy, fun hm ↦ hz (H.inner.eq_one _ (zoneExpand hm hd le_rfl))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x ho hi
    have hx := (Finset.mem_inter.1 hi).2
    exact ⟨Finset.mem_inter.2 ⟨ho, siteNbhd_mono (Finset.Subset.refl _) (by omega) hx⟩,
      H.outer.eq_one x hx⟩
  · intro x hx hn y hy
    have hd := nb (Finset.mem_inter.1 hy).1
    exact inside hn (hY.1 (Finset.mem_inter.1 hy).2) (by omega)
  · intro x hx hn y hy
    have hd := nb (Finset.mem_inter.1 hy).1
    exact outside hn (hY.1 (Finset.mem_inter.1 hy).2) (by omega)
  intro x hx i hi hi'
  have dist (z : Site C.size) (hz : d1 x z ≤ C.L ^ i) : dinf z x ≤ C.L ^ i := by
    rw [dinf_comm]
    exact (dinf_le_d1 _ _).trans hz
  rcases le_or_gt i h with hs | hs
  · have hv := Nat.pow_le_pow_right C.L_pos hs
    have near {z : Site C.size} (hz : d1 x z ≤ C.L ^ i) (y : Site C.size)
        (hy : y ∈ siteNbhd {x} (C.L ^ i + 2)) : dinf y z ≤ 4 * C.L ^ h := by
      have hy' := nb hy
      have hz' := (dinf_le_d1 _ _).trans hz
      exact (dinf_triangle _ x _).trans (by omega)
    have hI {z : Site C.size} (hz : d1 x z ≤ C.L ^ i) (hn : θ z ≠ 0) (y : Site C.size) (hy : y ∈ siteNbhd {x} (C.L ^ i + 2)) (hyY : y ∈ Y) : y ∈ I :=
      inside hn hyY (near hz y hy)
    have hO {z : Site C.size} (hz : d1 x z ≤ C.L ^ i) (hn : θ z ≠ 1) (y : Site C.size) (hy : y ∈ siteNbhd {x} (C.L ^ i + 2)) (hyY : y ∈ Y) : y ∈ O :=
      outside hn hyY (near hz y hy)
    have hxx : d1 x x ≤ C.L ^ i := by simp [d1_self]
    by_cases h₁ : ∀ z, d1 x z ≤ C.L ^ i → θ z = 1
    · exact .inl ⟨h₁, fun y hyX hy ↦ hI hxx (by rw [h₁ x hxx]; norm_num) y hy (hY.1 hyX)⟩
    by_cases h₀ : ∀ z, d1 x z ≤ C.L ^ i → θ z = 0
    · exact .inr (.inl ⟨h₀, fun y hyX hy ↦ hO hxx (by rw [h₀ x hxx]; norm_num) y hy (hY.1 hyX)⟩)
    push Not at h₁ h₀
    obtain ⟨v,hv',hv₁⟩ := h₁
    obtain ⟨u,hu,hu₀⟩ := h₀
    have hxW : x ∈ siteNbhd W t := (Finset.mem_inter.1 (hI hu hu₀ x (subset_siteNbhd _ _ (Finset.mem_singleton_self x)) (hY.1 hx))).2
    have hball := hY.2 x hx hxW i hi hs hi'
    exact .inr (.inr ⟨hs, fun y hy ↦ Finset.mem_inter.2 ⟨hI hu hu₀ y hy (hball hy),hO hv' hv₁ y hy (hball hy)⟩⟩)
  · have sub := hY.1
    rcases hfar x hx i hi hi' hs with hI | hO
    · exact .inl ⟨fun z hz ↦ H.inner.eq_one z (hI z ((dist z hz).trans (Nat.le_add_right _ _))),
        fun y hy hm ↦ Finset.mem_inter.2 ⟨sub hy, siteNbhd_mono (Finset.Subset.refl _)
          (by omega) (hI y (nb hm))⟩⟩
    · exact .inr (.inl ⟨fun z hz ↦ H.inner.eq_zero z (fun hm ↦
        hO z ((dist z hz).trans (Nat.le_add_right _ _))
          (siteNbhd_mono (Finset.Subset.refl _) (by omega) hm)),
        fun y hy hm ↦ Finset.mem_sdiff.2 ⟨sub hy, fun hn ↦ hO y (nb hm)
          (siteNbhd_mono (Finset.Subset.refl _) (by omega) hn)⟩⟩)

/-- The support test in `ZoneRoom` follows from the last four units of spare width.
Only layers which see the zone need numerical bounds. -/
theorem ZoneBand.zoneRoom (H : ZoneBand C h w r t p W θ χ)
    {Ω : ℕ → Finset (Site C.size)} {c₀ c : ℝ} {m : ℕ → ℝ}
    (hs : ∀ i ≤ j, ∀ x ∈ layerOf Ω j Finset.univ i,
      ∀ y ∈ (Y \ siteNbhd W r) ∩ siteNbhd W (r + w * C.L ^ h), dinf x y ≤ C.L ^ i →
      let q := c + 2 * (p : ℝ)⁻¹ * c + (p : ℝ)⁻¹ * c₀
      c₀ ≤ m i ∧ C.spacing i * q ≤ C.spacing h * m i ∧
        C.spacing i ^ 2 * q ≤ C.spacing h ^ 2 * m i) :
    ZoneRoom C Ω j h (Y \ siteNbhd W r) ((Y \ siteNbhd W r) ∩ siteNbhd W (r + w * C.L ^ h))
      χ c₀ c (p : ℝ)⁻¹ m := by
  intro i hi x hx y hy hd
  by_cases hz : ∀ z ∈ Y \ siteNbhd W r, dinf z y ≤ 2 → χ z = 0
  · exact .inl hz
  push Not at hz
  obtain ⟨z, -, hzy, hn⟩ := hz
  have hm : z ∈ siteNbhd W (t + 2 * (p * C.L ^ h)) :=
    Classical.byContradiction fun h' ↦ hn (H.outer.eq_zero _ h')
  have ha : 0 < C.L ^ h := pow_pos C.L_pos _
  have all (u : Site C.size) (hu : u ∈ Y \ siteNbhd W r) (hud : dinf u y ≤ 2) :
      u ∈ (Y \ siteNbhd W r) ∩ siteNbhd W (r + w * C.L ^ h) := by
    rw [dinf_comm] at hzy
    exact Finset.mem_inter.2 ⟨hu, zoneExpand hm ((dinf_triangle u y z).trans
      (show _ ≤ 4 * C.L ^ h by omega)) H.last⟩
  exact .inr ⟨all, hs i hi x hx y (all y hy (by simp)) hd⟩

end CoreLean.WilsonLoop
