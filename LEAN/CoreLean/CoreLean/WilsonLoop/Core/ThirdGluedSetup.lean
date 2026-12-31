module

public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.InnerNumbers
public import CoreLean.WilsonLoop.Core.InnerNumbersLayer
public import CoreLean.WilsonLoop.Core.SequenceLayers

/-!
# The two domains near a treated component

Core `eq:third-pair`, `prop:membership-chain`(b),(c). The annulus has radii
`5 M_c a_h` and `6 M_c a_h`. A layer which sees the annulus from one of its
own units away has index at most `h`, by separation and the absence of layer
`h + 1` within one more unit of that layer.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Blocks

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}
  {e R' : ℕ} {he' : e ≤ C.mT} {n j h w : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ}
  {W X Y : Finset (Site C.size)}

/-- The geometry and the factors of the two families in `prop:third-pair`.
Here `W` is the union of the second neighbourhoods and `Y` a neighbourhood
of the reading domain in the support of the comparison. -/
structure ZoneSetup.IsThirdZone (P : ZoneSetup D G) (W X Y : Finset (Site C.size))
    (w n j h : ℕ) (ρ : StepRadii) (θb K b q s β : ℝ)
    (Ω : ℕ → Finset (Site C.size)) (U : Config N C.size) : Prop where
  band : ∃ t p, w ≤ 12 * p ∧ ZoneBand C h w (5 * w * C.L ^ h) t p W P.θ P.χ ∧
    ThirdZoneNumbers C N n j h ρ θb K b q s p ∧ P.I = Y ∩ siteNbhd W t
  domain : P.X = X
  outer : P.O = Y \ siteNbhd W (5 * w * C.L ^ h)
  inner : P.I ⊆ Y ∩ siteNbhd W (6 * w * C.L ^ h)
  transition : P.E = P.O ∩ siteNbhd W (6 * w * C.L ^ h)
  overlap : P.Z = P.I ∩ P.O
  centre : P.U = U
  layers : P.Ω = Ω
  scale : P.j = j
  old : P.h = h
  exponent : P.β = β
  coefficient : P.CJ = ρ.CJ
  plaquette : P.ρ₀ = ρ.ρ₀
  form : P.ρ₁ = ρ.ρ₁
  target : P.d = innerTarget ρ n j
  common : P.dZ = fun _ ↦ 1 / 64
  outside : P.dO = fun _ ↦ 1 / 128
  outsideZ : P.dOZ = fun _ ↦ 1 / 128
  value : P.c₀ = 32 * q
  gradient : P.c = 512 * q
  radius : P.r = s

/-- The `ZoneSetup` for a third configuration near or inside the second
neighbourhoods. The gauge bound is required without rescaling only on
layers which meet the expanded annulus. -/
theorem exists_thirdZone [NeZero N] (D : DomainSeq C.toScales C.eM he R)
    (E : DomainSeq C.toScales e he' R') (hRM : C.L ≤ R' * C.L ^ e)
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (U : Config N C.size)
    (hchart : ZoneLogChart G s) (hv : ρ.IsValid N C.L)
    (hj : j ≤ C.k) (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    (hw : 24 ≤ w) (hY : siteNbhd X (C.L ^ h + 2) ⊆ Y)
    (hX : X ⊆ siteNbhd W (6 * w * C.L ^ h + C.L ^ (h + 1)))
    (hΩ : ∀ x ∈ siteNbhd W (6 * w * C.L ^ h + C.L ^ (h + 1)), x ∉ E.Ω (h + 1))
    (hband : ∀ i ≤ j, i ≤ h → ∀ x ∈ layerOf E.Ω j Finset.univ i,
      ∀ y ∈ (Y \ siteNbhd W (5 * w * C.L ^ h)) ∩ siteNbhd W (6 * w * C.L ^ h),
        dinf x y ≤ C.L ^ i → q ≤ innerNu ρ K * ρ.ρ₀ i)
    (hθ : θb ∈ Set.Icc 0 ρ.θ)
    (hl : j < n → ρ.θ * ρ.β / 4 ≤ ρ.θ - θb)
    (hu : ¬j < n → (ρ.θ - θb) / 32 ≤ ρ.θ ^ 2 - θb)
    (hK : 2 ^ 27 ≤ K) (hL : 512 * (C.L : ℝ) ^ 16 ≤ K)
    {A b₀ ω : ℝ} (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hω : 0 ≤ ω)
    (hb : A * (b₀ + ω) ≤ q) (hq : q ≤ 1 / 32768) (hs : 16 * q < s) :
    ∃ P : ZoneSetup D G, P.IsThirdZone W X Y w n j h ρ θb K (A * (b₀ + ω)) q s β E.Ω U := by
  obtain ⟨t,p,θ,χ,hp,B⟩ := exists_zoneBand C h (5 * w * C.L ^ h) hw W
  have H := thirdZoneNumbers (n := n) (j := j) (h := h) (C := C) hv hθ
    (innerGap hv hθ hl hu) hK hL hA hb₀ hω hb hq hs (show 2 ≤ p by omega)
  have heq : 5 * w * C.L ^ h + w * C.L ^ h = 6 * w * C.L ^ h := by ring
  have hsc {x} (hx : x ∈ siteNbhd W (6 * w * C.L ^ h + C.L ^ (h + 1))) :
      E.toDomSeq.sc x ≤ h := by
    by_contra! hlt
    exact hΩ x hx (E.mem_toDomSeq_Ω.1 ((E.toDomSeq.mem_iff x _).2 hlt))
  have hz : ∀ i ≤ j, ∀ x ∈ layerOf E.Ω j Finset.univ i,
      ∀ y ∈ (Y \ siteNbhd W (5 * w * C.L ^ h)) ∩ siteNbhd W (5 * w * C.L ^ h + w * C.L ^ h),
      dinf x y ≤ C.L ^ i → i ≤ h ∧ q ≤ innerNu ρ K * ρ.ρ₀ i := by
    rw [heq]
    intro i hi x hx y hy hxy
    have hy' := (Finset.mem_inter.1 hy).2
    have hx' := E.le_sc_of_mem_layerOf hi hx
    have hsy := hsc (siteNbhd_mono (Finset.Subset.refl W) (Nat.le_add_right _ _) hy')
    have hle : E.toDomSeq.sc x ≤ E.toDomSeq.sc y + 1 := by
      apply E.toDomSeq.sc_le_succ_of_dinf_le_pow (by rw [E.toDomSeq_RM]; exact_mod_cast hRM)
      rw [dinf_comm]
      exact hxy.trans (Nat.pow_le_pow_right C.L_pos hx')
    have hxy' := hxy.trans (Nat.pow_le_pow_right C.L_pos (show i ≤ h + 1 by omega))
    have hi' := hx'.trans (hsc (siteNbhd_siteNbhd_subset _ _ _
      (mem_siteNbhd.2 ⟨y,hy',hxy'⟩)))
    exact ⟨hi', hband i hi hi' x hx y hy hxy⟩
  let P := B.thirdZoneSetup D hG hGc U hchart hv H E.Ω_zero
    (fun _ _ ↦ E.Ω_anti (Nat.le_succ _)) hj hN hβ hY
    (fun _ hx _ hi hx' hlt ↦ absurd hlt (not_lt.2
      ((E.le_sc_of_mem_layerOf hi hx').trans (hsc (hX hx))))) hz
  refine ⟨P, ⟨t,p,hp,B,H,rfl⟩, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hlast := B.last
    rw [heq] at hlast
    exact Finset.inter_subset_inter (Finset.Subset.refl Y)
      (siteNbhd_mono (Finset.Subset.refl W) (show t ≤ 6 * w * C.L ^ h by omega))
  · rw [← heq]
    rfl

namespace ZoneSetup.IsThirdZone

variable {P : ZoneSetup D G} {Ω : ℕ → Finset (Site C.size)} {U : Config N C.size}

/-- The layer inequalities supplied to `innerOfExcess`, on the inner set
and on the overlap, from one bound in the old unit. -/
theorem innerLayerRoom (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    (hv : ρ.IsValid N C.L) (hθ : θb ∈ Set.Icc 0 ρ.θ)
    (T : DomainSeq C.toScales e he' R')
    (hl : ∀ x ∈ P.I, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.I i →
      i ≤ T.toDomSeq.sc x ∧ C.spacing i / C.spacing (T.toDomSeq.sc x) *
        (b * oldLayerDecay C.L h (T.toDomSeq.sc x)) ≤ (ρ.θ - θb) * innerNu ρ K * ρ.ρ₀ i) :
    let a := fun x ↦ 2 * ((C.L : ℝ) ^ 16 * (b * oldLayerDecay C.L h (T.toDomSeq.sc x)))
    ∀ ⦃Y' : Finset (Site C.size)⦄ ⦃d₀ d : ℕ → ℝ⦄,
      (Y' = P.I ∧ d₀ = innerFactor ρ j θb ∧ d = P.d) ∨
        (Y' = P.Z ∧ d₀ = (fun _ ↦ 1 / 128) ∧ d = P.dZ) →
      (∀ i, 0 ≤ d₀ i) ∧ (∀ i ≤ P.j, d₀ i ≤ d i) ∧
      (∀ i ≤ P.j, Real.sqrt N * (d₀ i * P.ρ₀ i) ≤ 1 / 512) ∧
      ∀ x ∈ Y', ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j Y' i →
        i ≤ T.toDomSeq.sc x ∧ C.spacing i / C.spacing (T.toDomSeq.sc x) * a x ≤ 1 / 1024 ∧
        20 * P.CJ * ρ.Cα * (C.spacing i / C.spacing (T.toDomSeq.sc x) * a x) ≤
          (d i - d₀ i) * P.ρ₀ i := by
  intro a Y' d₀ d heq
  obtain ⟨_,_,_,_,hn,_⟩ := H.band
  have hk := layerMargin_nonneg hv.β_nonneg (hv.β_le.trans (by norm_num))
    (hθ.1.trans hθ.2) hv.lt_one.le
  have hδ := sub_nonneg.2 hθ.2
  have hle (i) : innerFactor ρ j θb i ≤ innerTarget ρ n j i :=
    (le_add_of_nonneg_right (by positivity)).trans (hn.centre i).2
  have hsize (i) : 0 ≤ d₀ i ∧ d₀ i ≤ d i ∧ d i ≤ 1 := by
    rcases heq with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · rw [H.target]
      exact ⟨(hn.centre i).1, hle i, (hn.target i).2⟩
    · rw [H.common]
      norm_num
  have hsub : Y' ⊆ P.I := by
    rcases heq with ⟨rfl,-⟩ | ⟨rfl,-⟩
    · exact Finset.Subset.refl _
    · exact P.left
  refine ⟨fun i ↦ (hsize i).1, fun i _ ↦ (hsize i).2.1, ?_, ?_⟩
  · intro i _
    rw [H.plaquette]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv.ρ₀_nonneg i)
      ((hsize i).2.1.trans (hsize i).2.2)) (Real.sqrt_nonneg _)).trans (hn.small i).2
  · intro x hx i hi hxi
    obtain ⟨hx',hbound⟩ := hl x (hsub hx) _ hi (layerOf_mono _ _ hsub i hxi)
    obtain ⟨h₁,h₂,h₃⟩ := hn.inner i _ hx' hbound
    refine ⟨hx',h₁,?_⟩
    rw [H.coefficient, H.plaquette]
    rcases heq with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · rw [H.target]
      exact h₂
    · rw [H.common]
      exact h₃

/-- The factors for `isReadPair_of_family`, keeping the room on all lower
scales and the contracted estimate on the last one. -/
theorem readFactors [NeZero N] (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    (hv : ρ.IsValid N C.L) (hj : j ≤ n)
    {V : Config N C.size} {A : Form1 N C.size} {F : SecondEntryForms N C.size}
    (hV : P.Holds P.X P.d V A F) :
    let E := fun d ↦ ZoneRep D G β Ω j X d ρ.ρ₀ ρ.ρ₁ ρ.CJ V (P.entry V) U A F
    E (ρ.factor (if j < n then .strict else .large) j) ∧
    (j < n → E (fun i ↦ ρ.θ * layerFactor ρ.β j i - ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i))) ∧
    (j = n → E (fun i ↦ ρ.θ * layerFactorPlus ρ.θ ρ.β n i)) := by
  intro E
  have h₀ : (fun i ↦ C.toTorus (Ω i)) 0 = Set.univ := by
    exact (congrArg C.toScales.toTorus ((congrFun H.layers 0).symm.trans P.zero)).trans
      C.toScales.toTorus_univ
  have ha (i) (hi : i < j) : C.toTorus (Ω (i + 1)) ⊆ C.toTorus (Ω i) := by
    rw [← H.layers]
    exact C.toScales.toTorus_mono (P.anti _ (hi.trans_eq H.scale.symm))
  unfold Holds at hV
  rw [H.domain, H.target, H.exponent, H.layers, H.scale, H.plaquette, H.form, H.coefficient,
    H.centre] at hV
  have hβ := P.exponent.1.trans_eq H.exponent
  have hpos : 0 ≤ ρ.θ := le_trans (by norm_num) hv.half_le
  refine ⟨?_, ?_, ?_⟩
  · refine ExplicitConditions.mono (S := D.toSeqDom) (j := j)
      (d := ρ.factor (if j < n then .strict else .large) j)
      (Ω := fun i ↦ C.toTorus (Ω i)) (d' := innerTarget ρ n j) hβ h₀ ha ?_
      hv.ρ₀_nonneg hv.ρ₁_nonneg (zero_le_one.trans hv.one_le_CJ) hV
    intro i _
    unfold innerTarget
    split
    · exact sub_le_self _ (mul_nonneg (div_nonneg (mul_nonneg hpos hv.β_nonneg)
        (by norm_num)) (by positivity))
    · exact mul_le_of_le_one_left (layerFactorPlus_nonneg hpos hv.lt_one.le hv.β_nonneg
        (hv.β_le.trans (by norm_num)) _ _) hv.lt_one.le
  · intro h
    unfold innerTarget at hV
    simp only [ite_eq_left h] at hV
    exact hV
  · intro heq
    have hn : ¬j < n := heq.not_lt
    rw [← hj.antisymm heq.ge]
    unfold innerTarget at hV
    simp only [ite_eq_right hn] at hV
    exact hV


/-- Apply the bounds after `thirdOuterField` in the unit `a_h` on a slightly
larger set. Restriction to the two outer sets uses (b). The two extra fine
steps give the derivative estimate at every site of the transition. -/
theorem thirdOuterZone [NeZero N] (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    {V : Config N C.size} {A : Form1 N C.size} {F : SecondEntryForms N C.size}
    {T : Finset (Site C.size)} {r₀ r₁ : ℕ → ℝ}
    (hT : P.O ⊆ T) (hE : ∀ x ∈ P.E, ∀ μ ν, plaqCorners x μ ν ⊆ T)
    (hV : ExplicitConditions D.toSeqDom G P.β (fun _ ↦ Set.univ) h (C.toTorus T)
      (fun _ ↦ 1) r₀ r₁ P.CJ (V.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 (P.entry V))
      (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) (F.cast D.size_eq_N0).K
      (F.cast D.size_eq_N0).ψ (F.cast D.size_eq_N0).p)
    (hr₀ : r₀ h ≤ q) (hr₁ : r₁ h ≤ q)
    (hl : ∀ x ∈ P.O, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.O i →
      i ≤ h ∧ C.spacing i / C.spacing h * q ≤ innerNu ρ K * ρ.ρ₀ i) :
    P.Holds P.O P.dO V A F ∧ P.Holds P.Z P.dOZ V A F ∧
      ∀ x ∈ P.E, unitNorm P.U A (C.spacing P.h) x ≤ 2 * q := by
  obtain ⟨_,_,_,_,hn,_⟩ := H.band
  have small {Z : Finset (Site C.size)} (hz : Z ⊆ P.O) :
      P.Holds Z (fun _ ↦ 1 / 128) V A F := by
    refine ExplicitConditions.thirdZoneRestrict (D := D) (j := P.j)
      (Ω' := fun i ↦ C.toTorus (P.Ω i)) (d' := fun _ ↦ 1 / 128)
      (ρ₀ := P.ρ₀) (ρ₁ := P.ρ₁) hV P.exponent.1 rfl P.pos.le
      (C.toScales.toTorus_mono (hz.trans hT)) ?_
    intro x hx i m hi hm
    have he : m = h := hm.le.eq_or_lt.resolve_right (fun hlt ↦ hm.notMem hlt (Set.mem_univ _))
    subst m
    have hxi := ((D.inLayer_toTorus_iff hx).1 hi).2
    obtain ⟨hi', hs⟩ := hl x (hz hx) i hi.le (layerOf_mono _ _ hz _ hxi)
    obtain ⟨h₀,h₁⟩ := hn.outerField i q hs
    have hd := (div_pos (C.spacing_pos i) (C.spacing_pos h)).le
    have hq : q ≤ q + 10 * q := le_add_of_nonneg_right (mul_nonneg (by norm_num) hn.twist.1)
    rw [one_mul, one_mul, H.plaquette, H.form]
    exact ⟨hi', (mul_le_mul_of_nonneg_left (hr₀.trans hq) hd).trans h₀,
      (mul_le_mul_of_nonneg_left (hr₁.trans hq) hd).trans h₁⟩
  rw [H.outside, H.outsideZ, H.old]
  refine ⟨small (Finset.Subset.refl _), small P.right, ?_⟩
  intro x hx
  have hs := unitNorm_thirdZone D hV (hE x hx)
  rw [one_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hr₁ (by norm_num))

end ZoneSetup.IsThirdZone

end CoreLean.WilsonLoop
