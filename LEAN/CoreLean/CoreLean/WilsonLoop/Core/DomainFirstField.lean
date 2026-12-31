module

public import CoreLean.WilsonLoop.Core.BodyFirstField

/-!
# The first field of a chain on a general domain

Core, `prop:membership-operation` (its first field), `lem:boundary-field-first`, `lem:argument-admissible`(ii): the field `𝐇₃` on a union `Y` of cubes which contains every component it meets. The case of a body is `MinimiserConstants.IsBodyFirstBound`.

* `MinimiserConstants.IsFreeDataConstants.exists_domainFirstField`: at a pair with the explicit conditions on `Y`, over a regular gauge field, the field `𝐇₃` is defined in the frame of the pair, and its constraint field is small.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}

/-- **The field `𝐇₃` of a chain on a domain `Y` is defined, with small data** (Core, `prop:membership-operation`, its first field): `Y` and `Y₃` with `Y₃^∼ ⊆ Y` contain every component of `𝒳` which they meet, the pair `q` on `Y` has the representative `(U₀, A', F)` on the layers of the
new sequence, with the bounds `α` of the form and `γ₀` of the second entry, `U₀` is regular on `Y` with the constant `t`, and the boxes in `Y` are those at `U₀` and `ε`. Then in the frame of the pair the field is defined for all parameters on the cubes of `Y⁻`, and `a e^{112κ}‖𝔟‖ ≤ c₁₂`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_domainFirstField (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx},
      Cubes.IsUnionOfComponents 𝒳 Y₃ → Cubes.IsUnionOfComponents 𝒳 Y → (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆ (C.pi n ℓ.ord_le).unionSites Y →
      ∀ {κ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {βd Br t α γ₀ : ℝ}, A.AdmitsArguments (h𝒳.chainNewSeq hL) E.new βd t α γ₀ → t ≤ c → α ≤ 1 → 0 ≤ E.new.C₁₉ → 2 ≤ E.new.θ / 2 * C.M →
      ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ {bd : LayerBounds} {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {U₀ : GField G C.size} {A' : Form1 N C.size} {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q (SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀) A' F → (∀ i ≤ n, bd.form i ≤ α) → (∀ i ≤ n, bd.size i ≤ γ₀) →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀ ∈ regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y) hG t →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}, ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U₀ A' z →
      ∀ {a : ℝ}, 1 ≤ a → a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ E.new.c₁₂ →
      ∀ {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}, CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) (Cubes.shrink 1 Y) s₃ →
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) (Cubes.shrink 1 Y) ∧
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) a
          (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z E.eW_le_eM (q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))).pairConfig) := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstField_boundary
  refine ⟨c, hc₀, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y κ E βd Br t α γ₀ hE htc hα1 hC₁₉ hθ ε hε h16 h5 bd q U₀ A' F hrep hform hsize hreg R ρ B₆ z hbox a ha hc₁₂ s₃ hs
  obtain rfl := h𝔫.L_eq
  have heMc : eMc + 2 ≤ C.eM := (Nat.add_le_add_right hM₂ 2).trans C.eM₂_add_two_le
  have hUW : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀).extend 1) = SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀ := by
    funext b
    simp [SupportField.restrict, SupportField.extend_of_mem 1 _ b.2]
  -- the pair is a regular argument, at the sites of every set with a margin in `Y`
  have harg {Z : Finset (Site C.size)} (hZ : ∀ x ∈ Z, ∀ y, dinf y x ≤ 2 → y ∈ (C.pi n ℓ.ord_le).unionSites Y) :
      (h𝒳.chainNewSeq hL).IsRegularArgument hG n βd t α γ₀ Z q (SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀) A' F := by
    have h := hrep.isRegularArgument (hG := hG) (Z := Z) (t := t) (α := α) (γ₀ := γ₀) (subset_refl ((C.pi n ℓ.ord_le).unionSites Y)) ℓ.ord_le
      Label.AreSmallOld.chainNewSeq_Ω_succ (by rwa [hUW]) (fun x hx μ ν y hy ↦ ?_) hform hsize
    · rw [hUW] at h
      exact h
    · refine hZ x hx y ?_
      have hd (y : Site C.size) (ν : Fin 4) : dinf (y + unit C.size ν) y ≤ 1 := dinf_add_unit y ν
      have h₁ := hd x μ
      have h₂ := hd x ν
      have h₃ := (dinf_triangle _ (x + unit C.size μ) x).trans (Nat.add_le_add (hd (x + unit C.size μ) ν) h₁)
      simp only [plaqCorners, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · simp
      · omega
      · omega
      · exact h₃
  have hside := C.nine_mul_add_two_le_pi_side hL heMc ℓ.ord_le
  -- the sites near a union of cubes `V` with `V^∼ ⊆ Y`
  have hnear {V : Finset (Site C.size)} (hV : (C.pi n ℓ.ord_le).enlargeSites 1 V ⊆ (C.pi n ℓ.ord_le).unionSites Y) {x y w : Site C.size} (hw : w ∈ V) (hxw : dinf x w ≤ 9 * (C.L ^ eMc * C.L ^ n)) (hyx : dinf y x ≤ 2) :
      y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    refine hV ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
    have := dinf_triangle y x w
    omega
  have hsh : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) ⊆ (C.pi n ℓ.ord_le).unionSites Y := by
    rw [CubeGrid.enlargeSites_unionSites]
    exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _)
  have hdef : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) (Cubes.shrink 1 Y) :=
    hA.isCubeFieldDefined le_rfl hE hs (h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hY)) (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _))
      (harg fun x hx y hy ↦ hnear hsh hx (by simp) hy)
  refine ⟨hdef, ?_⟩
  have hover := (harg (Z := siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n))) fun x hx y hy ↦ by
      obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
      exact hnear hY₃Y hw hxw hy).isArgumentOver heMc (Y₃ := Y₃) (Y := Y) hY₃Y ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
  exact (H _ _ hC₁₉ |>.choose_spec.2 C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y _ _ κ E.new rfl rfl (hE.β_le.trans hE.βd_lt_one.le) hθ ε hε h16 h5 U₀ t α A' _ hover hE.t_nonneg htc hα1 _
    hdef R ρ B₆ z hbox 7 (by norm_num) (fun h ↦ absurd h (by norm_num)) a ha hc₁₂).1

end CoreLean.WilsonLoop

end
