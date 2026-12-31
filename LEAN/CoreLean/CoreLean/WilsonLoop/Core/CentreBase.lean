module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# Bases over the real centre of the third link

Core `prop:third-pair-base`, `eq:third-pair`. Both configurations use
the same localised sequence. The distance of the data is measured from
the real data of that link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n R L : ℕ} [NeZero R] {ℓ : Label C n} {𝔟 : BoundaryParams C G}
  {X Y : Finset (Site C.size)} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {nb : BaseNumbers} {ρ : StepRadii}
  {Z : MinimiserCentre G C.toScales} {U W : Config N C.size}

/-- The continued centre is a root of the second kind. Every transform of
the third minimiser in the chart of the identity with the stated distance
is a base over it. The transformation is only read on the reading sites. -/
theorem centreBase (hS : HasSupportMovedMinimiser K hr hG nb.Kd) (hK : K.IsMinimalOrbit hr hG)
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {J : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i))
    (hJ : J = C.toScales.toTorus (X ∩ ℓ.support)) (hXY : X ⊆ Y)
    (hd : ∀ i ≤ n, ∀ x ∈ siteNbhd X (2 + 4 * C.L ^ n),
      DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x})
    (hD : K.Fits (ℓ.labelSeqOn 𝔟 Y)) (hM : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc)
    (hsize : nb.ϱ ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    {heM₁ : K.eM₁ ≤ C.mT + C.k}
    (T : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ heM₁ K.R₂) (hT : T.sites = Y ∩ ℓ.linkSupport)
    (hdata : IsRegularData hr (ℓ.labelSeqOn 𝔟 Y) T.sites Z.data nb.ε)
    (hZ : (ℓ.labelSeqOn 𝔟 Y).IsCentreAt hr hG T.sites K.a₀v K.a₁v nb.Kd nb.ε Z.data Z)
    (hU : EqOnBondsIn X U Z.field.toConfig)
    (hε : 0 ≤ nb.ε) (hCd : nb.Kd.Cd' * nb.ε ≤ K.a₁v) (hη : 0 ≤ nb.η)
    (hv : ρ.IsValid N D₀.toSeqDom.L) (α : ℕ → ℝ)
    (hUl : IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor .large n i * ρ.reg i)
      (selfRoot hG D₀.toSeqDom n Ω J (U.cast D₀.size_eq_N0)).P) :
    let B := rootBases K hr hG nb ρ.Kreg ρ.reg D₀
    let D := ℓ.labelSeqOn 𝔟 Y
    let U' := U.cast D₀.size_eq_N0
    selfRoot hG D₀.toSeqDom n Ω J U' ∈ criticalRoots hG D₀.toSeqDom α B ∧
    B.holds n Ω J U' U' ∧
    ∀ {V : ComplexData N C.toScales} {W : Config N C.size}
      {t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi T.sites)
        (Z.data.toComplex i) nb.η (V i)) →
      (∀ x ∈ X ∩ ℓ.support, ∃ l ∈ G.lieC, ‖l‖ ≤ nb.η ∧ t x = expU (Complex.I • l)) →
      EqOnBondsIn (X ∩ ℓ.support) W ((D.centredMinimiser hG T.sites Z V).gauge t) →
      B.holds n Ω J U' (W.cast D₀.size_eq_N0) := by
  intro B D U'
  have hX : X ∩ ℓ.support ⊆ T.sites := by
    rw [hT]
    exact inter_subset_inter hXY ℓ.support_subset_linkSupport
  have hdom (i) (hi : i ≤ n) : Ω i ∩ J ⊆ C.toScales.toTorus (D.Ω i) := by
    rw [hΩ i, hJ]
    change C.toScales.toTorus (ℓ.Ω i) ∩ C.toScales.toTorus (X ∩ ℓ.support) ⊆ C.toScales.toTorus (D.Ω i)
    intro z hz
    obtain ⟨x,hx,hxz⟩ : ∃ x ∈ ℓ.Ω i, z ∈ Δ C.L C.k C.mT 0 (C.emb x) :=
      Scales.mem_toTorus.1 hz.1
    obtain ⟨y,hy,hyz⟩ : ∃ y ∈ X ∩ ℓ.support, z ∈ Δ C.L C.k C.mT 0 (C.emb y) :=
      Scales.mem_toTorus.1 hz.2
    have hxy : dinf x y ≤ 1 := by
      refine C.toScales.dinf_le_of_dist_le (x := x) (y := y) hyz ?_
      rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hxz
      rw [dist_comm, dist_eq_norm, Nat.cast_one, one_mul]
      exact hxz.trans (half_le_self (eta_pos C.L_pos).le)
    have hx' : x ∈ siteNbhd X (2 + 4 * C.L ^ n) :=
      mem_siteNbhd.2 ⟨y,(mem_inter.1 hy).1,hxy.trans (by omega)⟩
    exact Scales.mem_toTorus.2 ⟨x,mem_inter.2 ⟨hx,subset_minimalSeq_Ω_of_distGE
      (S := C.toScales) (heMc := 𝔟.heMc) (hn := ℓ.ord_le) (X := Y)
      hi (hd i hi x hx') (mem_singleton_self x)⟩,hxz⟩
  have base {V : ComplexData N C.toScales} {W : Config N C.size}
      {t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      (hm : ∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi T.sites)
        (Z.data.toComplex i) nb.η (V i))
      (ht : ∀ x ∈ X ∩ ℓ.support, ∃ l ∈ G.lieC, ‖l‖ ≤ nb.η ∧ t x = expU (Complex.I • l))
      (he : EqOnBondsIn (X ∩ ℓ.support) W ((D.centredMinimiser hG T.sites Z V).gauge t)) :
      B.holds n Ω J U' (W.cast D₀.size_eq_N0) := by
    let u := fun x ↦ if x ∈ X ∩ ℓ.support then t x else 1
    refine ⟨D.Ω, X ∩ ℓ.support, hdom, hJ.subset, ?_⟩
    unfold U'
    rw [Config.cast_cast, Config.cast_cast, Config.cast_rfl, Config.cast_rfl]
    refine ⟨𝔟.eMc, 𝔟.heMc, 27, inferInstance, D, heM₁, T, Z, V, u, 1,
      ⟨hD, le_rfl, hM, hsize⟩, fun _ _ ↦ Subset.refl _, hX, hdata, hZ, hm, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ X ∩ ℓ.support
      · rw [show u x = t x from ite_eq_left hx]
        exact ht x hx
      exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le.trans hη,
        by rw [show u x = 1 from ite_eq_right hx, smul_zero, expU_zero]⟩
    · intro d hd'
      rw [hU d (bondsIn_mono inter_subset_left hd')]
      simp [Config.gauge]
    · intro d hd'
      rw [he d hd']
      have hu (x) (hx : x ∈ X ∩ ℓ.support) : u x = t x := ite_eq_left hx
      simp only [Config.gauge, hu _ (mem_bondsIn.1 hd').1, hu _ (mem_bondsIn.1 hd').2,
        Pi.one_apply, Subgroup.coe_one, mul_one]
  have hreg : D.IsRegularCentre hr hG T.sites K.a₀v K.a₁v Z :=
    hS.isRegularCentre (D := D) (Z := Z) (ε := nb.ε) hK hD hM le_rfl T hε hCd
      hdata hZ.restrict_field hZ.radius_eq hZ.bound_eq
  have hself : B.holds n Ω J U' U' := by
    refine base (V := Z.data.toComplex) (W := U) (t := 1) (fun _ _ ↦ .self hG hη)
      (fun _ _ ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le.trans hη,
        by rw [Pi.one_apply,smul_zero,expU_zero]⟩) ?_
    rw [hreg.centredMinimiser_eq (V := Z.data.toComplex) (fun _ _ _ _ _ ↦ rfl)]
    intro d hd'
    rw [hU d (bondsIn_mono inter_subset_left hd')]
    simp [Config.gauge]
  refine ⟨⟨n,Ω,J,U',rfl,(hΩ 0).trans ℓ.toDomainSeq.toSeqDom.Ω_zero,
    fun i _ ↦ ((hΩ (i + 1)).trans_subset
      (ℓ.toDomainSeq.toSeqDom.Ω_succ i)).trans_eq (hΩ i).symm,
    .inr (.inl ⟨ℓ.ord_le,hself,?_⟩)⟩, hself, fun {_ _ _} hm ht he ↦ base hm ht he⟩
  exact hUl.mono (β := ρ.reg) fun i hi ↦ mul_le_of_le_one_left (hv.reg_nonneg i)
    (hv.factor_mem (S := D₀.toSeqDom) .large hi).2

end CoreLean.WilsonLoop
