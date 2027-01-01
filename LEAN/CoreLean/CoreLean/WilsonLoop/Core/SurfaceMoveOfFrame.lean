module

public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.CutSourceForms
public import CoreLean.WilsonLoop.Core.SecondPairExists

/-!
# The pair of the second configuration supplies the forms at the surface — `lem:cut-source-size`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`, writes the second
configuration on `Y₂ ∖ 𝒲₂` as `W₂^ṽ = e^{ia₀𝔞''}U'`.  The pair `𝒫'₂` of `lem:cut-source-size` has
this configuration on the bonds of `Y₂ ∖ 𝒲₂`, and the configuration `U₂` of the fields of the term
on the others.  This file supplies for it the suppositions (b) and (c) of `lem:cut-source-size`.

## Main definitions

* `Label.surfaceField`: the background `V` of the pair, `U'` on `Y₂ ∖ 𝒲₂` and `U₂` on the others.
* `Label.surfaceForm`: the form `𝔞''`, continued by `0`, so that the pair is `e^{ia₀𝔞''}V`.

## Main statements

* `isSurfaceMove_ofBondsIn`: the bounds of a form off a set `W`, near which it vanishes, are those
  of a move next to `W`.
* `Label.AreSmallOld.IsSecondPairFrame.isSurfaceMove`: the supposition (b).
* `Label.AreSmallOld.IsSecondPairFrame.isCutSourceData`: the suppositions (b) and (c); (a) and the
  conditions on `θ` and `θ₁` are hypotheses.

## Implementation notes

* **The number `M₁`.**  The Core supposes `M₁ ≥ 4`.  Here it is `M₁ ≥ 5`.  Since `M₁` is a power
  of `L ≥ 28`, both say that it is not `1`.  The bonds from the sites at the distance `3a₀` of `𝒲₂`
  and their translates by one step have their ends within `5a₀`.
* **The factor `2`** in `r` comes from paths which cross `𝒲₂`: there `U₂` need not be trivial.

## References

* Core `lem:cut-source-size`(b), (c), `lem:second-pair-frame`, `def:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports Lattices LatticeKappa SeqDom SequenceIndex SequenceOperators

variable {N : ℕ} {G : GaugeGroup N}

/-! ### A move next to a surface -/

section Surface

variable {S : Scales} {W T D : Finset (Site S.size)} {h : ℕ} {β m : ℝ} {U V : Config N S.size}
  {A : Form1 N S.size}

/-- **The bounds of a form near the sites off a set `W`, as those of a move next to `W`** (Core
`lem:cut-source-size`(b)).  The form `A` is given on the bonds of a set `D` off `W`, with the bounds
`IsUnitBoundAt` over a configuration `U` which is trivial there, and vanishes on the bonds within
`5a₀` of `W`.  Continued by `0` it satisfies `IsSurfaceMove` on `T`, with twice the bound: a path
between two sites may cross `W`, and then both first differences are compared with those at a site
near `W`, which vanish. -/
theorem isSurfaceMove_ofBondsIn (hV : IsGField G V)
    (hV₁ : ∀ b ∉ bondsIn W, b.2 ∈ T → V b.1 b.2 = 1)
    (hTD : ∀ x ∈ T, siteNbhd {x} (S.L ^ h + 2) \ W ⊆ D)
    (hTW : ∀ x ∈ T, siteNbhd {x} (S.L ^ h) ∩ siteNbhd W 3 ⊆ T)
    (hU : ∀ b ∈ bondsIn D, b.2 ∈ T → U b.1 b.2 = 1) (hA : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC)
    (hA₀ : ∀ b ∈ bondsIn D, b.2 ∈ siteNbhd W 5 → b.2 + unit _ b.1 ∈ siteNbhd W 5 → A b.1 b.2 = 0)
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (hb : ∀ x ∈ D, x ∈ T → IsUnitBoundAt S U A h (S.L ^ h) β x m m) :
    IsSurfaceMove G W T h β (2 * m) V (Form1.ofBondsIn D fun b ↦ A b.1.1 b.1.2) := by
  classical
  set A' : Form1 N S.size := Form1.ofBondsIn D fun b ↦ A b.1.1 b.1.2 with hA'
  have hLh : 1 ≤ S.L ^ h := Nat.one_le_pow _ _ S.L_pos
  have hW {c c' : ℕ} {y z : Site S.size} (hy : y ∈ siteNbhd W c) (hyz : dinf z y + c ≤ c') :
      z ∈ siteNbhd W c' := by
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
    exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z y w).trans (by omega)⟩
  have hnb {x z : Site S.size} {c : ℕ} (hz : dinf z x ≤ c) : z ∈ siteNbhd {x} c :=
    mem_siteNbhd.2 ⟨x, mem_singleton_self x, hz⟩
  -- the values and the first differences near `W`
  have h₀ {y : Site S.size} (hy : y ∈ siteNbhd W 4) (μ : Fin 4) : A' μ y = 0 := by
    by_cases hyD : (μ, y) ∈ bondsIn D
    · exact (Form1.ofBondsIn_of_mem _ hyD).trans (hA₀ (μ, y) hyD
        (siteNbhd_mono subset_rfl (by norm_num) hy)
          (hW hy (by have := dinf_add_unit y μ; dsimp only; omega)))
    · exact Form1.ofBondsIn_of_notMem _ hyD
  have hg₀ {y : Site S.size} (hy : y ∈ siteNbhd W 3) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) 1 A' i y = 0 := by
    have h₁ := h₀ (siteNbhd_mono subset_rfl (by norm_num) hy) i.2
    have h₂ := h₀ (y := y + unit _ i.1) (hW hy (by have := dinf_add_unit y i.1; omega)) i.2
    simp [gradU, Dfw, h₁, h₂]
  -- the values and the first differences off `W`
  have h₁ {y : Site S.size} (hyT : y ∈ T) (hy : y ∉ siteNbhd W 2) {z : Site S.size}
      (hz : dinf z y ≤ 2) : z ∈ D :=
    hTD y hyT (mem_sdiff.2 ⟨hnb (hz.trans (by omega)), fun hzW ↦
      hy (mem_siteNbhd.2 ⟨z, hzW, (dinf_comm _ _).trans_le hz⟩)⟩)
  have hA₁ {y : Site S.size} (hyT : y ∈ T) (hy : y ∉ siteNbhd W 2) (μ : Fin 4) :
      A' μ y = A μ y :=
    Form1.ofBondsIn_of_mem (b := (μ, y)) _ (mem_bondsIn.2 ⟨h₁ hyT hy (by simp),
      h₁ hyT hy ((dinf_add_unit y μ).trans one_le_two)⟩)
  have hg₁ {y : Site S.size} (hyT : y ∈ T) (hy : y ∉ siteNbhd W 2) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) 1 A' i y = gradU (S.spacing 0 : ℂ) U A i y := by
    have e₁ : A' i.2 (y + unit _ i.1) = A i.2 (y + unit _ i.1) :=
      Form1.ofBondsIn_of_mem (b := (i.2, y + unit _ i.1)) _ (mem_bondsIn.2
        ⟨h₁ hyT hy ((dinf_add_unit y i.1).trans one_le_two), h₁ hyT hy ((dinf_triangle _
          (y + unit _ i.1) _).trans (add_le_add (dinf_add_unit _ _) (dinf_add_unit _ _)))⟩)
    have e₂ : U i.1 y = 1 := hU (i.1, y) (mem_bondsIn.2 ⟨h₁ hyT hy (by simp),
      h₁ hyT hy ((dinf_add_unit y i.1).trans one_le_two)⟩) hyT
    simp only [gradU, Dfw, e₁, e₂, hA₁ hyT hy, Pi.one_apply]
  have hinc (x z : Site S.size) : gradIncrement 1 A' x z [] =
      ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i z - gradU (S.spacing 0 : ℂ) 1 A' i x‖ := by
    simp only [gradIncrement, Config.hol_one, Ad_one]
  -- the first differences at a site which is near `W` in the unit of the distance of the pair
  have key {e w : Site S.size} {d : ℕ} (heT : e ∈ T) (hw : w ∈ siteNbhd W 2) (hew : d1 e w ≤ d)
      (hd : d ≤ S.L ^ h) : S.spacing h ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i e‖ ≤
        m * ((d : ℝ) / S.L ^ h) ^ β := by
    by_cases he : e ∈ siteNbhd W 3
    · rw [show (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i e) = 0 from funext (hg₀ he), norm_zero,
        mul_zero]
      positivity
    obtain ⟨γ, hγ⟩ := exists_shortest e w
    obtain ⟨b, hbγ, hb₁, hb₂⟩ := exists_mem_isPath_enters hγ.1 he
      (hγ.2.1.symm ▸ siteNbhd_mono subset_rfl (by norm_num) hw)
    have hbd := (between_of_shortest hγ b hbγ).2
    have hle : d1 e b.plus ≤ d := by omega
    have hb₂' : b.plus ∉ siteNbhd W 2 := fun h' ↦ hb₁ (hW h' (by
      have := (dinf_le_d1 _ _).trans (d1_plus b)
      omega))
    have hbT : b.plus ∈ T := hTW e heT (mem_inter.2 ⟨hnb ((dinf_comm _ _).trans_le
      ((dinf_le_d1 _ _).trans (hle.trans hd))), hb₂⟩)
    have he₂ : e ∉ siteNbhd W 2 := fun h' ↦ he (siteNbhd_mono subset_rfl (by norm_num) h')
    obtain ⟨γ', hγ'⟩ := exists_shortest e b.plus
    have h₂ := (hb e (h₁ heT he₂ (by simp)) heT).gradIncrement_le _ γ' hγ' (hle.trans hd)
    have h₃ : gradIncrement U A e b.plus γ' = ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i e‖ := by
      rw [gradIncrement, ← norm_neg]
      congr 1
      funext i
      rw [Pi.neg_apply, ← hg₁ hbT hb₂' i, ← hg₁ heT he₂ i, hg₀ hb₂ i]
      simp [Ad]
    rw [h₃] at h₂
    refine h₂.trans ?_
    have : (d1 e b.plus : ℝ) ≤ d := by exact_mod_cast hle
    gcongr
  refine ⟨hV, hV₁, fun b hb ↦ ?_, fun x hx ↦ h₀ (siteNbhd_mono subset_rfl (by norm_num) hx),
    fun x hx ↦ ?_, fun x hx hxT z hz hxz ↦ ?_⟩
  · by_cases hbD : b ∈ bondsIn D
    · rw [hA', Form1.ofBondsIn_of_mem _ hbD]
      exact hA b hbD
    · rw [hA', Form1.ofBondsIn_of_notMem _ hbD]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · obtain ⟨hxT, -⟩ := mem_sdiff.1 hx
    by_cases hx₂ : x ∈ siteNbhd W 2
    · have h₂ := siteNbhd_mono (Subset.refl W) (show 2 ≤ 3 by norm_num) hx₂
      rw [unitNorm, show (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i x) = 0 from funext (hg₀ h₂),
        show (fun μ ↦ A' μ x) = 0 from funext (h₀ (siteNbhd_mono subset_rfl (by norm_num) h₂))]
      simpa using hm
    · have h₂ := (hb x (h₁ hxT hx₂ (by simp)) hxT).unitNorm_le x (by simp [d1_self])
      rw [unitNorm, funext (hg₁ hxT hx₂), funext (hA₁ hxT hx₂)]
      exact h₂.trans (by linarith)
  obtain ⟨hx₀, -⟩ := mem_sdiff.1 hx
  obtain ⟨hz₀, -⟩ := mem_sdiff.1 hz
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  rw [hinc]
  by_cases H : ∃ w ∈ siteNbhd W 2, d1 x w + d1 w z = d1 x z
  · obtain ⟨w, hw, hxw⟩ := H
    have h₂ := key hx₀ hw (show d1 x w ≤ d1 x z by omega) hxz
    have h₃ := key hz₀ hw (show d1 z w ≤ d1 x z by rw [d1_comm]; omega) hxz
    refine (mul_le_mul_of_nonneg_left (norm_sub_le (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i z)
      fun i ↦ gradU (S.spacing 0 : ℂ) 1 A' i x) (by positivity)).trans ?_
    rw [mul_add]
    exact (add_le_add h₃ h₂).trans_eq (by ring)
  push Not at H
  have hW₂ {p : Site S.size} (hp : d1 x p + d1 p z = d1 x z) : p ∉ siteNbhd W 2 :=
    fun h' ↦ H p h' hp
  have hpT {p : Site S.size} (hp : d1 x p + d1 p z = d1 x z) : p ∈ T :=
    hxT (hnb ((dinf_comm _ _).trans_le ((dinf_le_d1 _ _).trans (by omega))))
  have hUp {ν : Fin 4} {p : Site S.size} (hp : d1 x p + d1 p z = d1 x z) : U ν p = 1 :=
    hU (ν, p) (mem_bondsIn.2 ⟨h₁ (hpT hp) (hW₂ hp) (by simp),
      h₁ (hpT hp) (hW₂ hp) ((dinf_add_unit p ν).trans one_le_two)⟩) (hpT hp)
  have hol : U.hol γ = 1 := AxialReference.hol_one γ fun b hb ↦ by
    obtain ⟨h₂, h₃⟩ := between_of_shortest hγ b hb
    obtain ⟨p, ν, _ | _⟩ := b
    · have := hUp (ν := ν) (p := p - unit _ ν) h₃
      simpa [Config.val] using this
    · exact hUp h₂
  have hx₂ := hW₂ (p := x) (by simp [d1_self])
  have hz₂ := hW₂ (p := z) (by simp [d1_self])
  have h₂ := (hb x (h₁ hx₀ hx₂ (by simp)) hx₀).gradIncrement_le z γ hγ hxz
  simp only [gradIncrement, hol, Ad_one] at h₂
  simp only [hg₁ hx₀ hx₂, hg₁ hz₀ hz₂]
  refine h₂.trans ?_
  have : 0 ≤ m * ((d1 x z : ℝ) / S.L ^ h) ^ β := by positivity
  linarith

end Surface

/-! ### The pair of the second configuration -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (ℓ P 𝒳) in
/-- **The background `V` of the pair `𝒫'₂`** (Core `lem:cut-source-size`(d): "the gauge field which
equals `U'` on the bonds of `𝒴` and `U₂` on those of `𝒲₂`"), for the field `U'` of
`lem:second-pair-frame`. -/
def surfaceField (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ : Site C.size → ℝ)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N C.size)
    (U U₂ : Config N C.size) : Config N C.size :=
  ℓ.cutPairConfig P.toOperationParams 𝒳 (ℓ.secondFrameField P 𝒳 Y θ v A U) U₂

variable (ℓ P 𝒳) in
/-- **The form `𝔞''` of the pair `𝒫'₂`** (Core `lem:cut-source-size`(b)): that of
`lem:second-pair-frame` on the bonds of `(Y ∖ 𝒲₂) ∩ W'`, and `0` on the others. -/
def surfaceForm (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ : Site C.size → ℝ)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y S₀ A : Form1 N C.size) : Form1 N C.size :=
  Form1.ofBondsIn (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) fun b ↦
    ℓ.secondFrameForm P 𝒳 Y θ v y S₀ A b.1.1 b.1.2

namespace AreSmallOld

variable [NeZero N] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A y : Form1 N C.size} {θ' : Site C.size → ℝ}
  {B : FlowBase N C.toScales} {β K t τ₀ ς s₂ sh : ℝ} {U₂ : Config N C.size}

omit [NeZero N] in
/-- The background of the pair is a gauge field. -/
theorem isGField_surfaceField {b tΛ : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ b tΛ U.toConfig h₀ v A) (hU₂ : IsGField G U₂) :
    IsGField G (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂) := fun μ x ↦ by
  unfold surfaceField cutPairConfig
  split_ifs
  exacts [hv.isGField_secondFrameField (GField.isGField_toConfig _) θ' μ x, hU₂ μ x]

omit [NeZero N] in
/-- **The sites next to `𝒲₂` and outside of it lie in `W'`** (Core, `def:chain-pair`(iv)): they lie in a treated component. -/
theorem mem_linkSupport_of_near_surfaceSites {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {Y : Finset (C.pi n ℓ.ord_le).Idx} {x z : Site C.size} (hx : x ∈ ℓ.surfaceSites P 𝒳 Y 𝔟.eMc)
    (hz : z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) (hzW : z ∉ ℓ.chainNbhd P 𝒳 2) : z ∈ ℓ.linkSupport := by
  obtain ⟨X, hX, -, hsub⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL (mem_inter.1 hx).2
  exact h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (hsub hz), hzW⟩)

namespace IsSecondPairFrame

omit [NeZero N] in
/-- **The supposition (b) of `lem:cut-source-size`** (Core) from `lem:second-pair-frame`: the form
`𝔞''` is a move next to `𝒲₂`, over the field `U'` continued by `U₂`, with
`r = 2K(s_h + ς a_h/a_n)`. -/
theorem isSurfaceMove (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh)
    (hM₁ : 5 ≤ 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hV : IsGField G (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂))
    (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), U₂ b.1 b.2 = 1) (hβ : 0 ≤ β)
    (hr : 0 ≤ K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))) :
    IsSurfaceMove G (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc) (P.oldOrder n) β
        (2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))))
          (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂)
            (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) := by
  have h28 : 28 * C.L ^ P.oldOrder n ≤
      C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
    twentyEight_mul_pow_le hL 𝔫.one_le_eMc (P.oldOrder n)
  have hL₁ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have hT {x : Site C.size}
      (hx : x ∈ ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc) :
      x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) := by
    rw [mul_assoc]
    exact (mem_inter.1 hx).2
  have hnb {x : Site C.size}
      (hx : x ∈ ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc) {c : ℕ}
      (hc : c ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) :
      siteNbhd {x} c ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
    (siteNbhd_mono subset_rfl hc).trans
      (h𝒳.siteNbhd_subset_unionSites 𝔫.toBoundaryParams hL hY hx)
  have hlink {x z : Site C.size} (hx : x ∈ ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc) (hz : z ∈ siteNbhd {x} (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) (hzW : z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2) : z ∈ ℓ.linkSupport :=
    h𝒳.mem_linkSupport_of_near_surfaceSites 𝔫.toBoundaryParams hL hx hz hzW
  refine isSurfaceMove_ofBondsIn hV (fun b hb hbT ↦ ?_)
    (fun x hx z hz ↦ mem_inter.2 ⟨mem_sdiff.2 ⟨hnb hx (by omega) (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩, hlink hx (siteNbhd_mono subset_rfl (by omega) (mem_sdiff.1 hz).1) (mem_sdiff.1 hz).2⟩)
    (fun x hx z hz ↦ ?_) (fun b hb hbT ↦ H.field_eq_one b hb (hT hbT)) H.form_mem
    (fun b hb h₁ h₂ ↦ H.form_eq_zero b hb (siteNbhd_mono subset_rfl hM₁ h₁)
      (siteNbhd_mono subset_rfl hM₁ h₂)) hβ hr fun x hx hxT ↦ H.isUnitBoundAt x hx (hT hxT)
  · unfold surfaceField cutPairConfig
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 h
      have hb₁ : b.2 + unit _ b.1 ∈ siteNbhd {b.2} 1 := mem_siteNbhd.2 ⟨_, mem_singleton_self _, dinf_add_unit _ _⟩
      refine H.field_eq_one b (mem_bondsIn.2 ⟨mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 hbT).1, mem_compl.1 h₁⟩, hlink hbT (mem_siteNbhd.2 ⟨_, mem_singleton_self _, (dinf_self _).trans_le (Nat.zero_le _)⟩) (mem_compl.1 h₁)⟩,
        mem_inter.2 ⟨mem_sdiff.2 ⟨hnb hbT (c := 1) (by omega) hb₁, mem_compl.1 h₂⟩, hlink hbT (siteNbhd_mono subset_rfl (by omega) hb₁) (mem_compl.1 h₂)⟩⟩) (hT hbT)
    · exact hU₂ b hb
  · obtain ⟨hz₁, hz₂⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨hnb hx (by omega) hz₁, siteNbhd_mono subset_rfl (by omega) hz₂⟩

omit [NeZero N] in
/-- **The suppositions of `lem:cut-source-size`** (Core) from `lem:second-pair-frame`: (b) with
`r = 2K(s_h + ς a_h/a_n)`, and (c) with `γ_c = K(γ₀ + s₂)`, for forms `F₀` of the current of the
base with numbers of at most `γ₀`.  The supposition (a), on the current of the configuration `U₂`
of the fields of the term, is that of `lem:inner-regular`. -/
theorem isCutSourceData (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh)
    (hM₁ : 5 ≤ 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hV : IsGField G (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂))
    (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), U₂ b.1 b.2 = 1) (hβ : 0 ≤ β)
    (hr : 0 ≤ K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))) {θ θ₁ : Site C.size → ℝ}
    (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc θ θ₁)
    (hθI : ∀ x, θ x ∈ Set.Icc 0 1) (hθI' : ∀ x, θ₁ x ∈ Set.Icc 0 1)
    (hθd : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n) {α : ℝ}
    (hcur : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P.toOperationParams 𝒳 j), b.2 ∈ ℓ.linkSupport → C.spacing j ^ 3 *
      ‖current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG U₂ b.1 b.2‖ ≤ α)
    {F₀ : SecondEntryForms N C.size} {γ₀ : ℝ}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
        fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y β γ₀) :
    h𝒳.IsCutSourceData 𝔫.toBoundaryParams hL Y₂ θ θ₁ (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂)
      (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
      (AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v)
        (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)))
      (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y Y₂ θ' v A
          U.toConfig B.config y F₀)
      β α (2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))) (K * (γ₀ + s₂)) := by
  obtain ⟨hF, hs, -⟩ := H.entry F₀ γ₀ hF₀ hs₀
  have hD : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳 :=
    fun x hx ↦ mem_compl.2 (mem_sdiff.1 (mem_inter.1 hx).1).2
  have hD' : ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 ⊆ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := fun x hx ↦ by
    obtain ⟨hxS, hxO⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 hxS).1, mem_compl.1 hxO⟩, h𝒳.mem_linkSupport_of_near_surfaceSites 𝔫.toBoundaryParams hL hxS (subset_siteNbhd _ _ (mem_singleton_self x)) (mem_compl.1 hxO)⟩
  have hUV : EqOnBondsIn
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
      (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig)
      (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂) := fun b hb ↦
    (eqOnBondsIn_cutPairConfig b (bondsIn_mono hD hb)).symm
  have hU₂V : (fun μ x ↦ if (μ, x) ∈ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2) then
      ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂ μ x else 1) = U₂ := by
    funext μ x
    split_ifs with h
    · exact ite_eq_right fun h' ↦ mem_compl.1 (mem_bondsIn.1 h').1 (mem_bondsIn.1 h).1
    · exact (hU₂ (μ, x) h).symm
  exact ⟨hθ, hθI, hθI', hθd, hU₂V.symm ▸ hcur, H.isSurfaceMove hM₁ hY hV hU₂ hβ hr,
    (hF.congr hUV).restrict hD', (hs.congr hUV).mono hD'⟩

end IsSecondPairFrame

end AreSmallOld

end Label

end CoreLean.WilsonLoop
