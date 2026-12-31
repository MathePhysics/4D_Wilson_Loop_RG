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

/-- **The frame of a pair with a configuration given on the whole lattice** (Core, `def:chain-entries`): the forms are those of `PairOn.frame`, and the configuration is `V`, which in the uses is that of the pair on the bonds of its domain. -/
def PairOn.frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) (X : Finset (Site m)) (V : Config N m) : PairFrame N m :=
  { q.frame a F X with config := V }

/-- The configuration of the frame is the given one. -/
theorem PairOn.pairConfig_frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) (X : Finset (Site m)) (V : Config N m) : (q.frameOver a F X V).pairConfig = V :=
  PairFrame.pairConfig_of_gauge_eq_one rfl

/-- **The second entry of the frame is that of the pair at the interior bonds of `X`**, if the configuration is that of the pair on the bonds of `X`. -/
theorem PairOn.pairEntry_frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) {X : Finset (Site m)} {V : Config N m} (hV : EqOnBondsIn X V q.toConfig) {b : Fin 4 × Site m} (hb : b ∈ innerBondsIn X) :
    (q.frameOver a F X V).pairEntry a b.1 b.2 = q.toForm b.1 b.2 := by
  have h₁ : q.toForm b.1 b.2 = ((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a q.toConfig b.1 b.2 :=
    SecondEntryForms.apply_eq_secondEntry_withConfig (F := F.restrictCells W) (a := a) (U := q.toConfig) (J := fun b : bondsIn X ↦ q.toForm b.1.1 b.1.2) hb
  have h₂ : (q.frameOver a F X V).pairEntry a b.1 b.2 = ((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a V b.1 b.2 := by
    change Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a V b.1 b.2) = _
    simp only [Ad, Units.val_one, inv_one, one_mul, mul_one]
  rw [h₁, h₂]
  simp only [SecondEntryForms.secondEntry, Pi.add_apply]
  rw [Ds2_congr a hV _ hb, D0_congr a hV _ (innerBondsIn_subset_bondsIn X hb)]

/-- **The field `𝐇₃` of a chain on a domain `Y` is defined, with small data** (Core, `prop:membership-operation`, its first field): `Y` and `Y₃` with `Y₃^∼ ⊆ Y` contain every component of `𝒳` which they meet, the pair `q` on `Y` has the representative `(U₀, A', F)` on the layers of the
new sequence, with the bounds `α` of the form and `γ₀` of the second entry, `U₀` is regular on `Y` with the constant `t`, and the boxes in `Y` are those at `U₀` and `ε`. Then in the frame of the pair, with any configuration `V` which is that of the pair on the bonds of `Y`, the field is defined for all parameters on the cubes of `Y⁻`, and `a e^{112κ}‖𝔟‖ ≤ c₁₂`. -/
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
      ∀ {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}, CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) (Cubes.shrink 1 Y) s₃ → ∀ {V : Config N C.size}, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) V q.toConfig →
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) (Cubes.shrink 1 Y) ∧
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) a
          (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z E.eW_le_eM (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V).pairConfig) := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstField_boundary
  refine ⟨c, hc₀, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y κ E βd Br t α γ₀ hE htc hα1 hC₁₉ hθ ε hε h16 h5 bd q U₀ A' F hrep hform hsize hreg R ρ B₆ z hbox a ha hc₁₂ s₃ hs V hV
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
  have hdef₀ : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) (Cubes.shrink 1 Y) :=
    hA.isCubeFieldDefined le_rfl hE hs (h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hY)) (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _))
      (harg fun x hx y hy ↦ hnear hsh hx (by simp) hy)
  -- the admissibility reads the configuration on the cubes of the field only
  have hsub : (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃) ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    CubeGrid.unionSites_mono ((hs.fieldCubes_subset.trans (union_subset (h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hY)) subset_rfl)).trans (Cubes.shrink_subset 1 Y))
  have hdef : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) (Cubes.shrink 1 Y) :=
    { parameters := hs
      K_mem := hdef₀.K_mem
      ψ_mem := hdef₀.ψ_mem
      p_mem := hdef₀.p_mem
      skew := hdef₀.skew
      adm := WalkFamilies.admissible_QXT_eqOn _ _ _ _ _ _ hdef₀.adm ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨by
        have h₁ : x.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, E.eW_le_eM]).symm ∈ (C.pi n ℓ.ord_le).unionSites Y := hsub hx
        have h₂ : (x + unit _ μ).cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, E.eW_le_eM]).symm ∈ (C.pi n ℓ.ord_le).unionSites Y := hsub hx'
        rw [Site.cast_add_unit] at h₂
        change V.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, E.eW_le_eM]) μ x = q.toConfig.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, E.eW_le_eM]) μ x
        rw [Config.cast_apply_eq, Config.cast_apply_eq]
        exact hV (μ, _) (mem_bondsIn.2 ⟨h₁, h₂⟩), rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ }
  refine ⟨hdef, ?_⟩
  have hover₀ := (harg (Z := siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n))) fun x hx y hy ↦ by
      obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
      exact hnear hY₃Y hw hxw hy).isArgumentOver heMc (Y₃ := Y₃) (Y := Y) hY₃Y ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
  have hover : h𝒳.IsArgumentOver hL hG eMc Y₃ Y U₀ t α A' (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) :=
    { regular := hover₀.regular
      mem_lieC := hover₀.mem_lieC
      norm_le := hover₀.norm_le
      norm_gradU_le := hover₀.norm_gradU_le
      gauge_eq := rfl
      config_eq := fun b hb ↦ (hV b hb).trans (hover₀.config_eq b hb) }
  exact (H _ _ hC₁₉ |>.choose_spec.2 C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y _ _ κ E.new rfl rfl (hE.β_le.trans hE.βd_lt_one.le) hθ ε hε h16 h5 U₀ t α A' _ hover hE.t_nonneg htc hα1 _
    hdef R ρ B₆ z hbox 7 (by norm_num) (fun h ↦ absurd h (by norm_num)) a ha hc₁₂).1

end CoreLean.WilsonLoop

end
