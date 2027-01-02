module

public import CoreLean.WilsonLoop.Core.ThirdGluedSetup
public import CoreLean.WilsonLoop.Core.ZoneHolderCutoff

/-!
# The third pair with three differences of the gauge cut-off

Core `prop:third-pair`, `eq:third-zone-field`. Keep the two charts,
the inner cut-off and the numerical allowances of the ordinary band.
Only the gauge cut-off and its support test change.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages LatticePaths

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}
  {n h w : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ}
  {W X Y : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)}

/-- The gauge cut-off of width `3p`. If the transition meets one
of the plaquettes read for an increment, the whole increment in the
outer chart is in the comparison region. -/
structure ZoneSetup.SmoothBand (P : ZoneSetup D G) where
  χ : Site C.size → ℝ
  holder : ZoneHolderCutoff C.toScales P.h (2 * P.κ) χ
  small : 0 < 2 * P.κ ∧ 2 * P.κ ≤ 1
  cut : IsUnitCutoff C.toScales P.h P.κ χ
  room : ZoneRoom C P.Ω P.j P.h P.O P.E χ P.c₀ P.c P.κ P.m
  near : ZoneNear C P.Ω P.j P.O P.E χ
  common : ∀ x ∈ P.O, x ∈ P.I → x ∈ P.E ∧ χ x = 1
  active : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j Finset.univ i,
    ∀ y ∈ P.O, dinf x y ≤ C.L ^ i → ∀ z ∈ P.O, dinf z y ≤ 2 → χ z ≠ 0 →
    i ≤ P.h ∧ ∀ u ∈ P.O, dinf x u ≤ C.L ^ i + 2 → u ∈ P.E

/-- The zone with the smoothed transition of `prop:third-pair`. -/
def ZoneSetup.SmoothBand.setup {P : ZoneSetup D G} (B : P.SmoothBand) : ZoneSetup D G :=
  { P with χ := B.χ, gaugeCut := B.cut, room := B.room, near := B.near, common := B.common }

/-- The smoothed band at the scale of the label. The two geometric
conditions are those of `ZoneBand.thirdZoneSetup`. The last four units
are reserved after the third convolution. The gradient of the cut-off is at most `12/w`. -/
theorem exists_zoneSmooth [NeZero N] (D : DomainSeq C.toScales C.eM he R)
    (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) (U : Config N C.size)
    (hchart : ZoneLogChart G s) (hv : ρ.IsValid N D.toSeqDom.L)
    (hj : n ≤ C.k) (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    (h0 : Ω 0 = Finset.univ) (ha : ∀ i < n, Ω (i + 1) ⊆ Ω i)
    (hw : 32 ≤ w) (hh : 2 ≤ C.L ^ h) 
    (hY : X ⊆ Y ∧ ∀ x ∈ X, x ∈ siteNbhd W (6 * w * C.L ^ h) → ∀ i ≤ n, i ≤ h → x ∈ layerOf Ω n X i → siteNbhd {x} (C.L ^ i + 2) ⊆ Y)
    (hfar : ∀ x ∈ X, ∀ i ≤ n, x ∈ layerOf Ω n X i → h < i →
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∈ siteNbhd W (5 * w * C.L ^ h + 4 * C.L ^ h)) ∨
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∉ siteNbhd W (6 * w * C.L ^ h)))
    (hband : ∀ i ≤ n, ∀ x ∈ layerOf Ω n Finset.univ i,
      ∀ y ∈ (Y \ siteNbhd W (5 * w * C.L ^ h)) ∩ siteNbhd W (6 * w * C.L ^ h),
        dinf x y ≤ C.L ^ i + 2 → i ≤ h ∧ 2 ^ 29 * q ≤ ρ.ρ₁ i)
    (hn : ∀ p, 2 ≤ p → ThirdZoneNumbers C N n n h ρ θb K b q s p) :
    ∃ P : ZoneSetup D G, P.IsThirdZone W X Y w n n h ρ θb K b q s β Ω U ∧
      P.lie = hG ∧ (0 < P.κ ∧ P.κ * w ≤ 12) ∧ Nonempty P.SmoothBand := by
  let r := 5 * w * C.L ^ h
  let O := Y \ siteNbhd W r
  let E := O ∩ siteNbhd W (r + w * C.L ^ h)
  have heq : r + w * C.L ^ h = 6 * w * C.L ^ h := by unfold r; ring
  have hz : ∀ i ≤ n, ∀ x ∈ layerOf Ω n Finset.univ i,
      ∀ y ∈ E, dinf x y ≤ C.L ^ i + 2 → i ≤ h ∧ 2 ^ 29 * q ≤ ρ.ρ₁ i := by
    unfold E
    rw [heq]
    exact hband
  obtain ⟨t,p,θ,χ,hp,hp2,hθ,hχ,hcut,hone,hzero,hgap,hlast⟩ :
      ∃ t p θ χ, w ≤ 12 * p ∧ 2 ≤ p ∧
        ZoneCutoff C.toScales h (r + 4 * C.L ^ h) p W θ ∧
        ZoneHolderCutoff C.toScales h (2 * (p : ℝ)⁻¹) χ ∧
        IsUnitCutoff C.toScales h (p : ℝ)⁻¹ χ ∧
        (∀ x ∈ siteNbhd W t, χ x = 1) ∧
        (∀ x ∉ siteNbhd W (t + 3 * (p * C.L ^ h)), χ x = 0) ∧
        r + 4 * C.L ^ h + 2 * (p * C.L ^ h) + 4 * C.L ^ h ≤ t ∧
        t + 3 * (p * C.L ^ h) + 4 * C.L ^ h ≤ r + w * C.L ^ h :=
    exists_zoneHolderBand C.toScales h r hw W
  obtain ⟨ψ,hψ⟩ : ∃ ψ, ZoneCutoff C.toScales h t p W ψ :=
    (exists_zoneCutoffs C.toScales h t 0 hp2 W).imp fun _ hψ ↦ hψ.choose_spec.1
  have B : ZoneBand C h w r t p W θ ψ := ⟨hθ,hψ,hgap,by omega⟩
  have ht : t ≤ 6 * w * C.L ^ h := by omega
  have hf : ∀ x ∈ X, ∀ i ≤ n, x ∈ layerOf Ω n X i → h < i →
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∈ siteNbhd W (r + 4 * C.L ^ h)) ∨
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∉ siteNbhd W t) :=
    fun x hx i hi hl hi' ↦ (hfar x hx i hi hl hi').imp_right fun hfar' y hy hmem ↦
      hfar' y hy (siteNbhd_mono (Finset.Subset.refl W) ht hmem)
  let P := B.thirdZoneSetup (n := n) (j := n) (Ω := Ω) (X := X) (Y := Y) (ρ := ρ)
    D hG hc U hchart hv (hn p hp2) h0 ha hj hN hβ ⟨hY.1, fun x hx hxW ↦ hY.2 x hx (siteNbhd_mono (Finset.Subset.refl W) ht hxW)⟩ hf hz hh
  have wide {z} (hz' : χ z ≠ 0) (u) (hu : u ∈ O) (hd : dinf u z ≤ 4 * C.L ^ h) :
      u ∈ E := by
    have hm : z ∈ siteNbhd W (t + 3 * (p * C.L ^ h)) :=
      Classical.byContradiction fun he ↦ hz' (hzero z he)
    exact Finset.mem_inter.2 ⟨hu,siteNbhd_mono (Finset.Subset.refl W) hlast
      (siteNbhd_siteNbhd_subset W _ _ (mem_siteNbhd.2 ⟨z,hm,hd⟩))⟩
  have hroom : ZoneRoom C Ω n h O E χ (32 * q) (512 * q) (p : ℝ)⁻¹
      (zoneTwist ρ) := by
    intro i hi x hx y hy hd
    by_cases hem : ∀ z ∈ O, dinf z y ≤ 2 → χ z = 0
    · exact .inl hem
    push Not at hem
    obtain ⟨z,_,hzy,hnz⟩ : ∃ z ∈ O, dinf z y ≤ 2 ∧ χ z ≠ 0 := hem
    rw [dinf_comm] at hzy
    let hnum := hz i hi x hx y (wide hnz y hy (by omega)) (hd.trans (Nat.le_add_right _ _))
    exact .inr ⟨fun u hu hud ↦ wide hnz u hu ((dinf_triangle u y z).trans (by omega)),
      zoneTwistBand hnum.1 (hn p hp2).twist.1 hnum.2⟩
  have hthird : P.IsThirdZone W X Y w n n h ρ θb K b q s β Ω U := by
    refine ⟨⟨t,p,hp,B,hn p hp2,rfl⟩, rfl, rfl, Finset.inter_subset_inter (Finset.Subset.refl Y)
      (siteNbhd_mono (Finset.Subset.refl W) ht), ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← heq]
    rfl
  have hκ : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hgrad : 0 < P.κ ∧ P.κ * w ≤ 12 := by
    have hp₀ : (0 : ℝ) < p := by linarith only [hκ]
    have hpw : (w : ℝ) ≤ 12 * p := by exact_mod_cast hp
    change 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ * w ≤ 12
    exact ⟨inv_pos.2 hp₀, by rw [inv_mul_le_iff₀ hp₀, mul_comm (p : ℝ) 12]; exact hpw⟩
  refine ⟨P,hthird,rfl,hgrad,⟨⟨χ,hχ,⟨?_,?_⟩,hcut,hroom,?_,?_,?_⟩⟩⟩
  · change 0 < 2 * (p : ℝ)⁻¹
    positivity
  · change 2 * (p : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact hκ
  · exact ZoneNear.of_support (Ω := Ω) (j := n) (X := O) (W := W) (s := t + 3 * (p * C.L ^ h)) (t := r + w * C.L ^ h) hh
      (fun z hz' ↦ Classical.byContradiction fun he ↦ hz' (hzero z he)) hlast (fun i hi x hx y hy hd ↦ (hz i hi x hx y hy hd).1)
  · exact fun x hx hi ↦ ⟨(P.common x hx hi).1,hone _ (Finset.mem_inter.1 hi).2⟩
  intro i hi x hx y hy hxy z _ hzy hnz
  rw [dinf_comm] at hzy
  have hl : i ≤ h := (hz i hi x hx y (wide hnz y hy (by omega)) (hxy.trans (Nat.le_add_right _ _))).1
  have hpw : C.L ^ i ≤ C.L ^ h := Nat.pow_le_pow_right C.L_pos hl
  refine ⟨hl,fun u hu hxu ↦ wide hnz u hu ?_⟩
  rw [dinf_comm] at hxu
  exact (dinf_triangle u x z).trans ((Nat.add_le_add hxu (dinf_triangle x y z)).trans (by omega))

end CoreLean.WilsonLoop
