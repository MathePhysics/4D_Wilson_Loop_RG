module

public import CoreLean.WilsonLoop.Core.ChainSecondFrame

/-!
# The transformation of the second link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`(iii) and its proof:
the transformation `h` of the second link, which is `v` on `𝒵''` and `u₀[𝐔]k₃` elsewhere, is `eh₀`
on `Y₂` with a function `e` near `1` and a transformation `h₀` with values in `G`, which does not
depend on the fields: `h₀ = v` on `𝒵''`, and `h₀(x) = h₀₃(y)` elsewhere, `h₀₃` the transformation of
the boxes at the reference field and `y` the point of the determining set with `x` in its block.

## Main definitions

* `Label.AreSmallOld.secondReference`: the transformation `h₀`.

## Main statements

* `Label.AreSmallOld.IsFirstFrame.exists_secondTransform_eq`: `h = eh₀` and the bound of `e - 1`.
* `Label.AreSmallOld.IsFirstFrame.norm_Ad_le`: `‖Ad_{k₃}^{±1}‖ ≤ 2` on `Y₂`.
* `Label.AreSmallOld.secondReference_of_mem`: `h₀ = v` on `𝒵''`.

## References

* Core, `prop:second-configuration`(iii) and its proof ("The transformation, the field, and the
  function"), `eq:second-frame-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The adjoint action of a product of an element near `1` and a unitary one is at most doubling. -/
theorem norm_Ad_mul_le_two [NeZero N] {G : GaugeGroup N} {w g : GLN} (hw : ‖(w : Mat) - 1‖ ≤ 1 / 4)
    (hg : g ∈ G.carrier) (X : Mat) : ‖Ad (w * g) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (w * g)⁻¹ X‖ ≤ 2 * ‖X‖ := by
  have hu := Units.norm_mul_norm_inv_le_two (by simp) w hw
  have key (a b : GLN) (hab : ‖(a : Mat)‖ * ‖((b : GLN) : Mat)‖ ≤ 2) (Y : Mat) :
      ‖(a : Mat) * Y * (b : Mat)‖ ≤ 2 * ‖Y‖ := by
    calc _ ≤ ‖(a : Mat)‖ * ‖Y‖ * ‖(b : Mat)‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ = ‖(a : Mat)‖ * ‖(b : Mat)‖ * ‖Y‖ := by ring
      _ ≤ _ := by gcongr
  constructor
  · rw [Ad_mul]
    exact (key w w⁻¹ hu _).trans_eq (by rw [SupportCont.opNorm_Ad_unitary (G.unitary _ hg)])
  · rw [mul_inv_rev, Ad_mul, SupportCont.opNorm_Ad_unitary (G.unitary _ (inv_mem hg))]
    have h := key w⁻¹ w (by rwa [mul_comm]) X
    rwa [Ad, inv_inv]

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label.AreSmallOld

/-- **The transformation `h₀` of the second link** (Core, `prop:second-configuration`(iii)): the
gauge `v` of the boxes on `𝒵''`, and elsewhere the transformations `h₀` of the boxes for the first
link, continued by `1`, at the points of the determining set of the sequence localised to `Y₃`. -/
def secondReference (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (Y₃ : Finset (Site C.size))
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → GLN) (x : Site C.size) : GLN :=
  if x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 then v x
  else ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) (bc (h𝒳.firstSetting 𝔟 hL Y₃).D'.toDomSeq x)

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- **`h₀ = v` on `𝒵''`** (Core, `prop:second-configuration`(iv)). -/
theorem secondReference_of_mem {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y₃ : Finset (Site C.size)}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size}
    (hx : x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳) :
    h𝒳.secondReference 𝔟 hL Y₃ h₀ v x = v x :=
  ite_eq_left hx

theorem glueTransform_mem (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (x : Site C.size) :
    ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) x ∈ G.carrier :=
  h𝒳.glueTransform_induction (p := (· ∈ G.carrier)) (one_mem _) fun _ _ _ ↦ Subtype.prop _

/-- `h₀` has its values in `G`. -/
theorem secondReference_mem {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y₃ : Finset (Site C.size)}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier) (x : Site C.size) :
    h𝒳.secondReference 𝔟 hL Y₃ h₀ v x ∈ G.carrier := by
  unfold secondReference
  split_ifs
  exacts [hv x, h𝒳.glueTransform_mem _]

variable [CompactSpace G.carrier] [NeZero N] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {K τ₀ s γ : ℝ}
  {B : FlowBase N C.toScales} {y₃ : Form1 N C.size}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size}

omit [CompactSpace G.carrier] in
/-- **`‖Ad_{k₃(x)}^{±1}‖ ≤ 2` on `Y₂ ∩ (W' ∪ 𝒵)`** (Core, the proof of `prop:second-configuration`), where the
transformation of the base is close to `1`. -/
theorem IsFirstFrame.norm_Ad_le (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
    (hγ : ‖(B.gauge x : Mat) - 1‖ ≤ γ)
    (hs : K * (s + γ) ≤ 1 / 4) (X : Mat) :
    ‖Ad (k₃ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k₃ x)⁻¹ X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨w, -, hw, hk⟩ := hK.gauge_eq x hx γ hγ (hs.trans (by norm_num))
  rw [hk]
  exact norm_Ad_mul_le_two (hw.trans hs) (h𝒳.glueTransform_mem _) X

/-- **`prop:second-configuration`(iii)** (Core): on `Y₂ ∩ (W' ∪ 𝒵)` the transformation `h` of the second link
is `eh₀` with values of `e` in `G^c` and `‖e - 1‖ ≤ 2ϑ + K(s + γ)`, where `ϑ` bounds the
transformations `u₀[𝐔]` of the boxes and `γ` the transformation of the base at the site. -/
theorem IsFirstFrame.exists_secondTransform_eq
    (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ ϑ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {U : Config N C.size}
    (hbox : ∀ X (hX : X ∈ 𝒳), X ⊆ Y₂ → (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s₀ (z X)
      (C.complexAverages U n) ϑ) (hϑ : 0 ≤ ϑ) (v : Site C.size → GLN)
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
    (hγ : ‖(B.gauge x : Mat) - 1‖ ≤ γ)
    (hs : K * (s + γ) ≤ 1) :
    ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ 2 * ϑ + K * (s + γ) ∧
      ℓ.secondTransform P.toOperationParams 𝒳 (ℓ.referenceTransform P 𝒳 𝔫 R s₀ z U) k₃ v x =
        w * h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v x := by
  obtain ⟨w, hw, hwn, hk⟩ := hK.gauge_eq x hx γ hγ hs
  have hKs : 0 ≤ K * (s + γ) := (norm_nonneg _).trans hwn
  rw [secondTransform, secondReference]
  split_ifs with hxZ
  · exact ⟨1, one_mem _, by simpa using by positivity, (one_mul _).symm⟩
  · obtain ⟨hu, hun⟩ : ℓ.referenceTransform P 𝒳 𝔫 R s₀ z U x ∈ G.complexified ∧
        ‖(ℓ.referenceTransform P 𝒳 𝔫 R s₀ z U x : Mat) - 1‖ ≤ ϑ :=
      h𝒳.glueTransform_induction (p := fun g ↦ g ∈ G.complexified ∧ ‖(g : Mat) - 1‖ ≤ ϑ)
        ⟨one_mem _, by simpa using hϑ⟩ fun X hX hxX ↦
          have h := hbox X hX (subset_of_mem_unionSites (ℓ := ℓ) hY hX hxX (mem_inter.1 hx).1)
          ⟨h.gauge_mem _, h.norm_gauge_sub_one_le _⟩
    refine ⟨_, mul_mem hu hw, ?_, by rw [hk, mul_assoc]⟩
    have hw₂ := norm_le_one_add_of_norm_sub_one_le (R := Mat) (by simp) (hwn.trans hs)
    set u := ℓ.referenceTransform P 𝒳 𝔫 R s₀ z U x
    have e : ((u * w : GLN) : Mat) - 1 = ((u : Mat) - 1) * (w : Mat) + ((w : Mat) - 1) := by
      push_cast; noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) hwn)
    calc _ ≤ ϑ * (1 + 1) := by gcongr
      _ = 2 * ϑ := by ring

end Label.AreSmallOld

end CoreLean.WilsonLoop
