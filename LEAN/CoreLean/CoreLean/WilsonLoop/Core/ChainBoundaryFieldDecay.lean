module

public import CoreLean.RegularAverages
public import CoreLean.WilsonLoop.Core.BoxPairConfigNear
public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.ChainBoundaryField
public import CoreLean.WilsonLoop.Core.ChainBoundaryFieldDifference
public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# Decay of the boundary field of a chain

Core, `lem:chain-boundary-fields`(i), `eq:chain-boundary-field`.
The comparison of the two minimisers is used with a weight that is
constant on the two blocks and has no decay elsewhere.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.ChainBoundaryField

open SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e R : ℕ}
  {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] [NeZero R] in
/-- The two possible readings away from the collar. The first property
of `lem:localised-background` identifies the original layer there. -/
theorem layer_of_notMem_collarBonds {e' R' n m : ℕ} {he' : e' ≤ S.mT}
    {D₀ : DomainSeq S e' he' R'} (hW : W ⊆ D₀.Ω n) (htop : D.Ω (n + 1 + 1) = ∅)
    (h₀ : ∀ j (hj : j ≤ S.k), D.layerBonds j hj \ D₀.layerBonds j hj ⊆
      S.bondsMeeting j hj (siteNbhd Wᶜ m))
    (j : ℕ) (hj : j ≤ S.k) (a : Fin 4 × Site (S.cellNum j))
    (ha : a ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W) (hc : a ∉ D.collarBonds W m j hj) :
    (j = n + 1 ∧ a ∈ S.bondsMeeting j hj (D₀.Ω (n + 1))) ∨
      (j = n ∧ a ∉ S.bondsMeeting j hj (D₀.Ω (n + 1))) := by
  obtain ⟨hd,hw⟩ := mem_inter.1 ha
  have hd₀ : a ∈ D₀.layerBonds j hj := by
    by_contra h
    exact hc (DomainSeq.mem_collarBonds.2 ⟨hd,h₀ j hj (mem_sdiff.2 ⟨hd,h⟩)⟩)
  have hmax := DomainSeq.le_of_mem_layerBonds htop hd
  obtain ⟨hmem,hx,hy⟩ := D₀.mem_layerBonds.1 hd₀
  have hmin : n ≤ j := by
    by_contra! h
    exact hx (D₀.Ω_anti h (hW (Scales.mem_bondsWithin.1 hw).1))
  rcases show j = n + 1 ∨ j = n by omega with rfl|rfl
  · exact .inl ⟨rfl,Scales.mem_bondsMeeting.2 hmem⟩
  · exact .inr ⟨rfl,fun ho ↦ (Scales.mem_bondsMeeting.1 ho).elim hx hy⟩

omit [NeZero N] [NeZero R] in
/-- The mixed data at complex arguments differ from the real averages by
a move of size at most `2 η + 4 p`. Here `η = K_h ‖B̂‖`, and `p = C_s p_b`
bounds the deviation in `exists_norm_fieldAverage_sub_mixedData_le_on`. -/
theorem exists_mixedAverages_move [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c > (0 : ℝ), ∀ {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
      {n : ℕ} (hn : n + 1 ≤ S.k) {Ω W : Finset (Site S.size)},
      D.Ω (n + 1 + 1) = ∅ → D.Ω (n + 1) ⊆ Ω →
      (S.cells n (Nat.le_of_succ_le hn)).IsUnion W → (S.cells (n + 1) hn).IsUnion W →
      (S.cells (n + 1) hn).IsUnion Ω →
      ∀ {V : GField G (S.cellNum n)} {V' : GField G (S.cellNum (n + 1))}
        {Q : Config N S.size} {Z : Data G S} {p η : ℝ},
      0 ≤ p → 0 ≤ η → 2 * p + η ≤ c →
      G.IsMoveOn (S.bondsWithin n (Nat.le_of_succ_le hn) W) V.toConfig η
        (S.complexAverage n (Nat.le_of_succ_le hn) Q) →
      G.IsMoveOn (S.bondsWithin (n + 1) hn W ∩ S.bondsMeeting (n + 1) hn Ω) V'.toConfig η
        (S.complexAverage (n + 1) hn Q) →
      (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W,
        ‖(Z.toComplex j b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) -
          ((mixedData S hr Ω n hn V' V).toComplex j b.1 b.2 :
            Matrix (Fin N) (Fin N) ℂ)‖ ≤ p) →
      ∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W)
        (Z.toComplex j) (2 * η + 4 * p) (mixedAverages Ω hn Q j) := by
  obtain ⟨r₀,h₀,_,hmove⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨min r₀ (1 / 16), by positivity, ?_⟩
  intro S e R he D n hn Ω W htop hsub hW hW' hΩ V V' Q Z p η hp hη hc hV hV' hdev j hj
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.1 hc
  let T := D.layerBonds j hj ∩ S.bondsWithin j hj W
  let F := mixedData S hr Ω n hn V' V
  have h₁ : G.IsMoveOn T (Z.toComplex j) (2 * p) (F.toComplex j) := by
    refine hmove hp (by linarith only [hp,hη,hc₁]) (fun b _ ↦ Subgroup.mem_sup_right
      (G.carrier.mul_mem (F j b.1 b.2).2 (G.carrier.inv_mem (Z j b.1 b.2).2))) ?_
    intro b hb
    erw [LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Z j b.1 b.2).2), norm_sub_rev]
    exact hdev j hj b hb
  have h₂ : G.IsMoveOn T (F.toComplex j) η (mixedAverages Ω hn Q j) := by
    intro b hb
    unfold F
    obtain ⟨hd,hw⟩ := mem_inter.1 hb
    have hj' := DomainSeq.le_of_mem_layerBonds htop hd
    by_cases ho : b ∈ S.bondsMeeting j hj Ω
    · classical
      -- off the bonds which meet `Ω` the average is replaced by the base
      obtain ⟨U,hU⟩ : ∃ U : Config N (S.cellNum (n + 1)), ∀ μ y, U μ y =
          if (μ, y) ∈ S.bondsMeeting (n + 1) hn Ω then S.complexAverage (n + 1) hn Q μ y
          else V'.toConfig μ y := ⟨_,fun _ _ ↦ rfl⟩
      have hUm : G.IsMoveOn (S.bondsWithin (n + 1) hn W) V'.toConfig η U := by
        intro c hc
        by_cases ho' : c ∈ S.bondsMeeting (n + 1) hn Ω
        · rw [hU,ite_eq_left ho']
          exact hV' c (mem_inter.2 ⟨hc,ho'⟩)
        · rw [hU,ite_eq_right ho']
          exact ⟨0,(G.lieCSubmodule hG).zero_mem,norm_zero.trans_le hη,by simp⟩
      have hUb : S.complexStraightData (n + 1) hn U j b.1 b.2 =
          S.complexStraightData (n + 1) hn (S.complexAverage (n + 1) hn Q) j b.1 b.2 := by
        rw [Scales.complexStraightData_apply hn hj',Scales.complexStraightData_apply hn hj']
        split_ifs with hc
        · rfl
        · exact (hU _ _).trans (ite_eq_left (mem_bondsMeeting_of_cubeOf_ne hΩ hj' ho hc))
      have h := hUm.complexStraightData hG hη hW' hj' b hw
      rw [hUb] at h
      rw [Scales.complexStraightData_of_le hn hj' V'.toConfig] at h
      rw [mixedAverages,ComplexData.piecewise_apply_of_mem hj ho,Data.toComplex_apply,
        mixedData_of_mem hj ho,(fieldAverage_straightExt S hr hj' hn V').1]
      erw [← Config.toConfig_gridExt (S.cellsOn hj' hn) V'] at h
      exact h
    · have hj₀ : j ≤ n := by
        by_contra! h
        obtain rfl : j = n + 1 := by omega
        exact ho (Scales.mem_bondsMeeting.2 (((D.mem_layerBonds.1 hd).1).imp (@hsub _) (@hsub _)))
      have h := hV.complexStraightData hG hη hW hj₀ b hw
      rw [Scales.complexStraightData_of_le _ hj₀ V.toConfig] at h
      rw [mixedAverages,ComplexData.piecewise_apply_of_notMem hj ho,Data.toComplex_apply,
        mixedData_of_notMem hj ho,(fieldAverage_straightExt S hr hj₀ _ V).1]
      erw [← Config.toConfig_gridExt (S.cellsOn hj₀ (Nat.le_of_succ_le hn)) V] at h
      exact h
  exact (h₁.trans hG h₂ hc₂).mono subset_rfl (by linarith only [hp,hη])

/-- The part of `MinimiserConstants.IsMinimalOrbit.exists_relative_centredMinimiser`
used here, projecting the current move to its layer move. The comparison
applies to arbitrary changes of data, with no assumption of decay. -/
def HasLayerComparison (G : GaugeGroup N) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (δ C : ℝ) (V₁ V₂ : ComplexData N S)
    (P Q : Config N S.size) : Prop :=
  ∀ (Y : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ),
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W,
      ‖Y i b‖ ≤ 1 / 16 ∧ V₂ i b.1 b.2 = expU (Complex.I • Y i b) * V₁ i b.1 b.2) →
    ∀ κ : Site S.size → ℝ, (∀ x ∈ W, 0 ≤ κ x) →
    (∀ x ∈ W, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W,
      ‖Y i b‖ ≤ κ x * Real.exp
        (δ / 2 * D.siteDist (bc D.toDomSeq x) ((S.cells i hi).centre b.2))) →
    ∃ H w, D.IsLayerMove G W P (fun x ↦ C * κ x) H w Q

omit [NeZero N] in
/-- A change of data on the bonds of the sets `Sb`. The comparison weight is
chosen after the two blocks `T` have been fixed. -/
theorem HasLayerComparison.move_of_collar {P Q : Config N S.size} {V₀ V₁ V₂ : ComplexData N S}
    {δ C η₁ η₂ d : ℝ} {Sb : ∀ j, j ≤ S.k → Finset (Fin 4 × Site (S.cellNum j))} {T : Finset (Site S.size)}
    (hc : HasLayerComparison G D W δ C V₁ V₂ P Q)
    (hδ : 0 ≤ δ) (ha : 0 ≤ η₁) (hb : 0 ≤ η₂) (hs : η₁ + η₂ ≤ 1 / 256)
    (h₁ : ∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W)
        (V₀ j) η₁ (V₁ j))
    (h₂ : ∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W)
        (V₀ j) η₂ (V₂ j))
    (heq : ∀ j (hj : j ≤ S.k), ∀ a ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W,
      a ∉ Sb j hj → V₁ j a.1 a.2 = V₂ j a.1 a.2)
    (hT : T ⊆ W) (hd : ∀ x ∈ T, ∀ j (hj : j ≤ S.k), ∀ a ∈ Sb j hj,
      d ≤ D.siteDist (bc D.toDomSeq x) ((S.cells j hj).centre a.2)) :
    ∃ H w, D.IsLayerMove G T P
      (fun _ ↦ C * (5 / 4 * (η₁ + η₂) * Real.exp (-(δ / 2 * d)))) H w Q := by
  classical
  let a := 5 / 4 * (η₁ + η₂)
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hex : ∀ j (b : Fin 4 × Site (S.cellNum j)), ∃ y : Mat, ∀ hj : j ≤ S.k,
      b ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W →
        ‖y‖ ≤ a ∧ V₂ j b.1 b.2 = expU (Complex.I • y) * V₁ j b.1 b.2 ∧
        (b ∉ Sb j hj → y = 0) := by
    intro j b
    by_cases hj : j ≤ S.k
    swap
    · exact ⟨0,fun h ↦ (hj h).elim⟩
    by_cases ht : b ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W
    swap
    · exact ⟨0,fun _ h ↦ (ht h).elim⟩
    by_cases hm : b ∈ Sb j hj
    · obtain ⟨y,hy,hy'⟩ := (h₁ j hj).exists_move_between (h₂ j hj) hs ht
      exact ⟨y,fun _ _ ↦ ⟨hy,hy',fun h ↦ (h hm).elim⟩⟩
    · exact ⟨0,fun _ _ ↦ ⟨by simpa using ha₀, by simp [heq j hj b ht hm],fun _ ↦ rfl⟩⟩
  choose Y hY using hex
  let l := fun x ↦ if x ∈ T then d else 0
  let κ := fun x ↦ a * Real.exp (-(δ / 2 * l x))
  have hκ (x) : 0 ≤ κ x := by unfold κ; positivity
  obtain ⟨H,w,hw⟩ := hc Y (fun j hj b h ↦ ⟨(hY j b hj h).1.trans
    (by unfold a; linarith only [hs]), (hY j b hj h).2.1⟩) κ (fun x _ ↦ hκ x) (by
      intro x _ j hj b h
      by_cases hm : b ∈ Sb j hj
      swap
      · rw [(hY j b hj h).2.2 hm,norm_zero]
        exact mul_nonneg (hκ x) (Real.exp_pos _).le
      have hl : l x ≤ D.siteDist (bc D.toDomSeq x) ((S.cells j hj).centre b.2) := by
        unfold l
        split
        · exact hd x ‹x ∈ T› j hj b hm
        · exact D.siteDist_nonneg _ _
      unfold κ
      rw [mul_assoc, ← Real.exp_add]
      exact (hY j b hj h).1.trans (le_mul_of_one_le_right ha₀
        (Real.one_le_exp_iff.2 (by
          linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ δ / 2 by positivity)]))))
  exact ⟨H,w,hw.mono hT fun x hx ↦ by simp [κ,l,hx,a]⟩

/-- The boundary field of a minimiser at complex data, `eq:chain-boundary-field`.
Here `Q` is the configuration on the large support, `Q'` its restriction
from `HasSupportMovedMinimiser.exists_centredMinimiser_restrict_eq`, and
`P` the smaller minimiser with the mixed data. One may take
`B = 3 K_h + 4 C_s` in the comparison of the data. The sets `Sb` contain the
bonds on which the mixed data can differ from the averages. -/
theorem exists_chain_boundary_field [CompactSpace G.carrier] (hG : G.LieInput)
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R),
      2 * S.L ≤ R * S.L ^ e →
      ∀ {W Ω : Finset (Site S.size)} {n : ℕ} (hn : n + 1 ≤ S.k)
      {Q : Config N S.size} {Z : MinimiserCentre G S} {d δ p η α t s η₁ η₂ : ℝ}
      {Sb : ∀ j, j ≤ S.k → Finset (Fin 4 × Site (S.cellNum j))},
      let hi := Nat.le_of_succ_le hn
      let V₁ := mixedAverages Ω hn Q
      let V₂ := S.complexAverages Q
      let P := D.centredMinimiser hG W Z V₁
      let Q' := D.centredMinimiser hG W Z V₂
      0 ≤ α → α ≤ c → 0 ≤ t → 0 ≤ s → t + s ≤ c →
      SupportField.restrict W Z.field ∈ regularFields D W hG α →
      D.IsMovedConfig Z.field t s P → D.IsMovedConfig Z.field t s Q' →
      EqOnBondsIn W Q Q' →
      0 ≤ η₁ → 0 ≤ η₂ → η₁ + η₂ ≤ 1 / 256 → η₁ + η₂ ≤ B * (p + η) →
      (∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W)
        (Z.data.toComplex j) η₁ (V₁ j)) →
      (∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W)
        (Z.data.toComplex j) η₂ (V₂ j)) →
      (∀ j (hj : j ≤ S.k), ∀ a ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W,
        a ∉ Sb j hj →
        (j = n + 1 ∧ a ∈ S.bondsMeeting j hj Ω) ∨ (j = n ∧ a ∉ S.bondsMeeting j hj Ω)) →
      0 ≤ δ → HasLayerComparison G D W δ C V₁ V₂ P Q' →
      ∀ {b : Fin 4 × Site (S.cellNum n)}, b ∈ S.bondsMeeting n hi (D.Ω n) →
      S.bondCells hi b ⊆ W → (∀ x ∈ S.bondCells hi b, ∀ j (hj : j ≤ S.k), ∀ a ∈ Sb j hj,
        d ≤ D.siteDist (bc D.toDomSeq x) ((S.cells j hj).centre a.2)) →
      ‖(↑(S.complexAverage n hi Q b.1 b.2 * (S.complexAverage n hi P b.1 b.2)⁻¹) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r ∧
      ‖localBoundary D hG W Z V₁ Q hi b‖ ≤ K * (p + η) * Real.exp (-(δ / 2 * d)) := by
  obtain ⟨c₀,K₀,hc₀,hK₀,havg⟩ := DomainSeq.exists_isMoveOn_complexAverage hG L
  obtain ⟨c₁,K₁,hc₁,hK₁,hdiff⟩ := exists_chain_boundary_difference hG L
  have hK := one_pos.trans_le hK₀
  have hr₀ := hr.pos
  let u := min (1 / 512) (min r (1 / 2) / 5)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min c₁ (min c₀ (u / K₀)), 2 * K₁ * C * (5 / 4 * B), by positivity, by positivity, ?_⟩
  intro S hS hmT e R he _ D hRM W Ω n hn Q Z d δ p η α t s η₁ η₂ Sb hi V₁ V₂ P Q'
    hα ha ht hs hts hZ hP hQ heq hη₁ hη₂ hηs hsize h₁ h₂ hoff hδ hcmp b hb hbW hd
  simp only [le_min_iff] at ha hts
  have he' : S.complexAverage n hi Q b.1 b.2 = S.complexAverage n hi Q' b.1 b.2 :=
    Scales.complexAverage_congr fun d hd ↦ heq d (bondsIn_mono hbW hd)
  have hnear : ‖(↑(S.complexAverage n hi Q b.1 b.2 * (S.complexAverage n hi P b.1 b.2)⁻¹) :
      Mat) - 1‖ ≤ min r (1 / 2) := by
    have hT : ∀ a ∈ ({b} : Finset _), a ∈ S.bondsMeeting n hi (D.Ω n) ∧
        S.bondCells hi a ⊆ W := by simpa using And.intro hb hbW
    have hp := (havg hS hmT D hRM hα ha.2.1 hZ ht hs hts.2.1 hP hi hT).2
    have hq := (havg hS hmT D hRM hα ha.2.1 hZ ht hs hts.2.1 hQ hi hT).2
    have hu' := (le_div_iff₀' hK).1 hts.2.2
    have hu₁ : K₀ * (t + s) ≤ 1 / 512 := hu'.trans (min_le_left _ _)
    have hu₂ : K₀ * (t + s) ≤ min r (1 / 2) / 5 := hu'.trans (min_le_right _ _)
    obtain ⟨Y,hY,heY⟩ := hp.exists_move_between hq (by linarith only [hu₁]) (mem_singleton_self b)
    rw [he',heY,mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hY.trans (by linarith only [hu₁]))).trans
      (by linarith only [hu₂,hY])
  refine ⟨hnear.trans (min_le_left _ _),?_⟩
  obtain ⟨H,w,hw⟩ := hcmp.move_of_collar (V₀ := Z.data.toComplex) hδ hη₁ hη₂ hηs h₁ h₂
    (fun j hj a ha h ↦ mixedAverages_off_collar (hoff j hj a ha h)) hbW hd
  let q := C * (5 / 4 * (η₁ + η₂) * Real.exp (-(δ / 2 * d)))
  have hq (x) (hx : x ∈ S.bondCells hi b) (μ : Fin 4) :
      D.spacingAt x * ‖H μ x‖ + ‖(w x : Mat) - 1‖ ≤ q :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ x) μ)
      (D.spacingAt_pos x).le) _).trans (hw.size_le x hx)
  have hquot := (hdiff hS hmT D hRM hα ha.1 ht hs hts.1 hZ hZ hP hQ hi hb hbW
    (H := H) (ω := w) hw.eq_gauge_moveC (fun d _ ↦ hw.mem_lieC d.1 d.2)
    (fun _ ↦ q) (fun _ ↦ q) zero_le_one hq (by simp)).1
  have hq' : (S.bondCells hi b).sup' ⟨_,S.centre_mem_bondCells_left hi b⟩
      (fun _ ↦ q) ≤ q := (sup'_le_iff _ _).2 fun _ _ ↦ le_rfl
  have hquot' := hquot.trans (mul_le_mul_of_nonneg_left hq' hK₁.le)
  rw [localBoundary,boundaryValue_one_one,Average.logU,norm_smul,norm_neg,Complex.norm_I,one_mul]
  refine (RegularAverages.norm_LogM_le (hnear.trans (min_le_right _ _))).trans ?_
  rw [he']
  refine (mul_le_mul_of_nonneg_left hquot' zero_le_two).trans ?_
  unfold q
  have hnum := mul_le_mul_of_nonneg_left hsize
    (by positivity : 0 ≤ 2 * K₁ * C * (5 / 4) * Real.exp (-(δ / 2 * d)))
  linarith only [hnum]

/-- The complex gauge of `lem:chain-boundary-fields`(ii) on the two
localisations. Property (a) ensures that a layer bond below the top
cannot cross the boundary of the upper domain. -/
theorem localBoundary_cellGauge {e' R' n : ℕ} {he' : e' ≤ S.mT}
    {D₀ : DomainSeq S e' he' R'} {hn : n + 1 ≤ S.k}
    (hW : W ⊆ D₀.Ω n) (htop : D.Ω (n + 1 + 1) = ∅)
    (hsub : ∀ j, D.Ω j ⊆ D₀.Ω j)
    (h₀ : ∀ j (hj : j ≤ S.k), D.layerBonds j hj \ D₀.layerBonds j hj ⊆
      S.bondsMeeting j hj (siteNbhd Wᶜ (20 * S.L ^ e * S.L ^ (n + 1))))
    (h₁ : ∀ x ∈ W, x ∈ siteNbhd Wᶜ (21 * S.L ^ e * S.L ^ (n + 1)) →
      x ∈ D₀.Ω (n + 1) ∨ ∀ z ∈ D₀.Ω (n + 1), 2 * S.L ^ (n + 1) ≤ Blocks.dinf x z)
    {Q : Config N S.size} {Z Z' : MinimiserCentre G S} {hG : G.LieInput}
    {b : Fin 4 × Site (S.cellNum n)} (hb : S.bondCells (Nat.le_of_succ_le hn) b ⊆ W)
    (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    let w := D₀.cellGauge v
    let V := mixedAverages (D₀.Ω (n + 1)) hn Q
    let hi := Nat.le_of_succ_le hn
    EqOnBondsIn W (D.centredMinimiser hG W Z' (V.gauge (D.cellGauge w)))
      ((D.centredMinimiser hG W Z V).gauge (D.cellGauge w)) →
    localBoundary D hG W Z' (mixedAverages (D₀.Ω (n + 1)) hn (Q.gauge w)) (Q.gauge w) hi b =
      Ad (w ((S.cells n hi).centre b.2)) (localBoundary D hG W Z V Q hi b) := by
  intro w V hi hg
  have hw : D.cellGauge w = w := by
    funext x
    have hsc : D.toDomSeq.sc x ≤ D₀.toDomSeq.sc x :=
      (D₀.toDomSeq.mem_iff x _).1 (hsub _ (D.toDomSeq.mem_sc x))
    change w (bc D.toDomSeq x) = _
    rw [D.bc_toDomSeq_eq_centre_cubeOf]
    exact DomainSeq.cellGauge_centre_cubeOf v hsc _
  rw [hw] at hg
  have heq : D.centredMinimiser hG W Z'
      (mixedAverages (D₀.Ω (n + 1)) hn (Q.gauge w)) =
      D.centredMinimiser hG W Z' (V.gauge w) := by
    refine DomainSeq.centredMinimiser_congr fun i hi a ha hwa ↦
      mixedAverages_gauge htop (hsub _) ha ?_
    intro j hj hj' x hx
    let X := (S.cells i hi).centre a.2
    let Y := (S.cells i hi).centre (a.2 + unit _ a.1)
    have hx' : x = X ∨ x = Y := by simpa [X,Y] using hx
    have hxW : x ∈ W := by
      obtain ⟨hX,hY⟩ := Scales.mem_bondsWithin.1 hwa
      exact hx'.elim (fun h ↦ h.symm ▸ hX) (fun h ↦ h.symm ▸ hY)
    by_cases hji : j ≤ i
    · rcases hx' with rfl|rfl <;> exact congrArg w (Scales.centre_cubeOf_centre hj hi hji _)
    refine DomainSeq.cellGauge_centre_cubeOf v ((D₀.toDomSeq.mem_iff x j).1 ?_) hj
    change x ∈ D₀.Ω j
    rw [hj']
    split
    swap
    · exact hW hxW
    rename_i hmeet
    have hin : i ≤ n := by rw [hj',ite_eq_left hmeet] at hji; omega
    have hₘ : a ∉ D₀.layerBonds i hi := by
      intro h
      obtain ⟨_,hX,hY⟩ := D₀.mem_layerBonds.1 h
      have ha' := D₀.Ω_anti (show i + 1 ≤ n + 1 by omega)
      exact (Scales.mem_bondsMeeting.1 hmeet).elim (fun h ↦ hX (ha' h)) (fun h ↦ hY (ha' h))
    have hnear := Scales.mem_bondsMeeting.1 (h₀ i hi (mem_sdiff.2 ⟨ha,hₘ⟩))
    have hd : Blocks.dinf X Y ≤ S.L ^ (n + 1) :=
      ((S.cells i hi).dinf_centre_add_unit_le a.2 a.1).trans
        (Nat.pow_le_pow_right S.L_pos (by omega))
    have hdist (z : Site S.size) (hz : z = X ∨ z = Y) : Blocks.dinf x z ≤ S.L ^ (n + 1) := by
      rcases hx' with rfl|rfl <;> rcases hz with rfl|rfl
      · simp
      · exact hd
      · exact (Blocks.dinf_comm _ _).trans_le hd
      · simp
    have hnb (z) (hz : z = X ∨ z = Y)
        (hz' : z ∈ siteNbhd Wᶜ (20 * S.L ^ e * S.L ^ (n + 1))) :
        x ∈ siteNbhd Wᶜ (21 * S.L ^ e * S.L ^ (n + 1)) := by
      obtain ⟨y,hy,hzy⟩ := mem_siteNbhd.1 hz'
      refine mem_siteNbhd.2 ⟨y,hy,(Blocks.dinf_triangle x z y).trans
        ((Nat.add_le_add (hdist z hz) hzy).trans ?_)⟩
      have h := Nat.le_mul_of_pos_left (S.L ^ (n + 1)) (pow_pos S.L_pos e)
      rw [show (21 : ℕ) = 1 + 20 by decide,add_mul,one_mul,add_mul]
      exact Nat.add_le_add_right h _
    have hnx := hnear.elim (hnb X (.inl rfl)) (hnb Y (.inr rfl))
    refine (h₁ x hxW hnx).resolve_right fun h ↦ ?_
    have hpos : 0 < S.L ^ (n + 1) := pow_pos S.L_pos _
    rcases Scales.mem_bondsMeeting.1 hmeet with hX|hY
    · have := (h X hX).trans (hdist X (.inl rfl))
      omega
    · have := (h Y hY).trans (hdist Y (.inr rfl))
      omega
  unfold localBoundary
  rw [heq]
  exact localBoundary_gauge hb hg

/-- Real data in the polydisc give a value in the real Lie algebra.
The equality on `W` is the restriction in `lem:chain-boundary-fields`(i).
Both sets of data may be specified only on the layers of `W`. -/
theorem exists_localBoundary_real [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
      {W : Finset (Site S.size)} {Z : MinimiserCentre G S} {a₀ a₁ B ρ t a : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀ a₁ B →
      D.IsMinimiserPolydisc hr hG W a₀ a₁ Z ρ t a →
      0 ≤ a → a ≤ a₁ → 0 ≤ B * a → B * a ≤ c →
      ∀ {V₁ V₂ : ComplexData N S} {Q : Config N S.size},
      EqOnBondsIn W Q (D.centredMinimiser hG W Z V₂) →
      (∀ V ∈ [V₁,V₂], ∃ F : Data G S, ∀ j (hj : j ≤ S.k),
        G.IsMoveOn (D.layerBonds j hj ∩ S.bondsWithin j hj W) (Z.data.toComplex j) ρ
          (F.toComplex j) ∧
        ∀ d ∈ D.layerBonds j hj ∩ S.bondsWithin j hj W, V j d.1 d.2 = F.toComplex j d.1 d.2) →
      ∀ {n : ℕ} (hi : n ≤ S.k) {b : Fin 4 × Site (S.cellNum n)},
      b ∈ S.bondsMeeting n hi (D.Ω n) → S.bondCells hi b ⊆ W →
      ‖(↑(S.complexAverage n hi Q b.1 b.2 *
        (S.complexAverage n hi (D.centredMinimiser hG W Z V₁) b.1 b.2)⁻¹) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      localBoundary D hG W Z V₁ Q hi b ∈ G.lie := by
  obtain ⟨c,hc,H⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c,hc,?_⟩
  intro S hS e R he _ D W Z a₀ a₁ B ρ t a hD hZ ha ha₁ hB hc' V₁ V₂ Q hQ hreal n hi b hb hbW hn
  have key (V) (hv : V ∈ [V₁,V₂]) :
      S.complexAverage n hi (D.centredMinimiser hG W Z V) b.1 b.2 ∈ G.carrier := by
    obtain ⟨F,hF⟩ := hreal V hv
    have hm := fun j hj ↦ (hF j hj).1
    have heq : D.centredMinimiser hG W Z V = D.centredMinimiser hG W Z F.toComplex :=
      DomainSeq.centredMinimiser_congr fun j hj d hd hw ↦
        (hF j hj).2 d (mem_inter.2 ⟨hd,hw⟩)
    let U := axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀ a₁ F
    have hu : U ∈ regularFields D W hG (B * a) :=
      hD.axialMinimiser_mem_regularFields _ ha ha₁ (hZ.regular hm)
    have hU : EqOnBondsIn (S.bondCells hi b) (D.centredMinimiser hG W Z F.toComplex)
        (U.extend 1).toConfig := by
      intro d hd
      have hw := bondsIn_mono hbW hd
      rw [hZ.real hm hw, GField.toConfig, SupportField.extend_of_mem _ _ hw]
    rw [heq, Scales.complexAverage_congr hU, ← H hS D hD.two_mul_L_le hG hB hc' hu
      (SupportField.restrict_extend 1 U) 1 hi b hb hbW]
    exact Subtype.prop _
  refine localBoundary_mem_lie hr ?_ (key V₁ (by simp)) hn
  have heq : S.complexAverage n hi Q b.1 b.2 =
      S.complexAverage n hi (D.centredMinimiser hG W Z V₂) b.1 b.2 :=
    Scales.complexAverage_congr fun d hd ↦ hQ d (bondsIn_mono hbW hd)
  rw [heq]
  exact key V₂ (by simp)

end CoreLean.WilsonLoop.ChainBoundaryField

end
