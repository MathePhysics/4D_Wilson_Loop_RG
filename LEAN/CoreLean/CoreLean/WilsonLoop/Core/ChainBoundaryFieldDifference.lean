module

public import CoreLean.CubeContourBall
public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.MovedConfigAverages
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The averages of the two third configurations

Core, `lem:chain-boundary-fields`(iii). Only the bonds of the two blocks
enter the comparison. For a change outside the ball of the relative
average theorem the separate bounds of the two averages suffice.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.ChainBoundaryField

open AverageHolo DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A uniform bound on each average and its inverse, supplied by the
small move of a regular field in `eq:moved-minimiser`. -/
theorem exists_average_norms (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)} {U : GField G S.size} {α t s : ℝ},
      0 ≤ α → α ≤ c → 0 ≤ t → 0 ≤ s → t + s ≤ c →
      SupportField.restrict W U ∈ regularFields D W hG α →
      ∀ {P : Config N S.size}, D.IsMovedConfig U t s P →
      ∀ {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)},
      b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ W →
      S.IsAverageDefined i hi P b ∧
        ‖(S.complexAverage i hi P b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 ∧
        ‖(↑(S.complexAverage i hi P b.1 b.2)⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
  obtain ⟨r,hr⟩ := G.exists_isLogRadius
  obtain ⟨c₀,h₀,H₀⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  obtain ⟨c,K,hc,hK,H⟩ := exists_isMoveOn_complexAverage hG L
  have hK₀ := one_pos.trans_le hK
  refine ⟨min c₀ (min c (1 / 4 / K)), by positivity, ?_⟩
  intro S hS hmT e R he D hRM W U α t s hα ha ht hs hts hU P hP i hi b hb hbW
  simp only [le_min_iff] at ha hts
  have hm : S.complexAverage i hi U.toConfig b.1 b.2 ∈ G.carrier := by
    rw [← H₀ hS D hRM hG hα ha.1 hU rfl U hi b hb hbW]
    exact Subtype.prop _
  obtain ⟨hdef,hmove⟩ := H hS hmT D hRM hα ha.2.1 hU ht hs hts.2.1 hP hi
    (T := {b}) (by simpa using And.intro hb hbW)
  obtain ⟨Y,_,hY,hM⟩ := hmove b (mem_singleton_self _)
  have hY' := hY.trans ((le_div_iff₀' hK₀).1 hts.2.2)
  have hn := norm_expU_I_smul_sub_one_le_two_mul (hY'.trans (by norm_num))
  have hn' := (expU (Complex.I • Y)).norm_inv_sub_one_le_two_mul hn (by linarith)
  refine ⟨hdef b (mem_singleton_self _), ?_, ?_⟩
  · rw [hM,Units.val_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (RetainedSmallField.norm_unit_le_one (G.unitary _ hm))).trans
        ((norm_le_one_add_of_norm_sub_one_le (le_of_eq (norm_one : ‖(1 : Mat)‖ = 1))
          hn).trans (by linarith)))
  · rw [hM,mul_inv_rev,Units.val_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (RetainedSmallField.norm_unit_inv_le_one (G.unitary _ hm))).trans
        ((norm_le_one_add_of_norm_sub_one_le (le_of_eq (norm_one : ‖(1 : Mat)‖ = 1))
          hn').trans (by linarith)))

omit [NeZero N] in
private theorem norm_gauged_quotient {M v w : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {Y : Matrix (Fin N) (Fin N) ℂ} {K t : ℝ} (hK : 0 ≤ K) (ht : (1 + 4 * K) * t ≤ 1 / 4)
    (hM : ‖(M : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2)
    (hi : ‖(↑M⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2)
    (hv : ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t)
    (hw : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t)
    (hY : ‖Y‖ ≤ K * t) :
    ‖(↑(v * (expU (Complex.I • Y) * M) * w⁻¹ * M⁻¹) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 16 * (1 + 4 * K) * t := by
  have ht₀ := (norm_nonneg _).trans hv
  have hKt := mul_nonneg hK ht₀
  have he := norm_expU_I_smul_sub_one_le_two_mul (hY.trans (by linarith))
  have hv' : ‖(↑(v * expU (Complex.I • Y)) : Mat) - 1‖ ≤ (1 + 4 * K) * t := by
    have hh := norm_mul_mul_sub_one_le hv he
      (show ‖(1 : Mat) - 1‖ ≤ 0 by simp)
    simp only [mul_one, add_zero] at hh
    rw [Units.val_mul]
    refine hh.trans ?_
    linarith only [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) (norm_nonneg Y),
      hY]
  rw [← mul_assoc, mul_assoc (16 : ℝ), show (16 : ℝ) = 4 * 4 by norm_num]
  exact Units.norm_mul_mul_inv_mul_inv_sub_one_le (K := 4) (by norm_num)
    ((mul_le_mul hM hi (norm_nonneg _) zero_le_two).trans_eq (by norm_num)) hv'
    (hw.trans (by linarith)) ht

/-- The small-change part of `eq:chain-boundary-difference`. Pull the
move back through the base gauge before applying
`prop:relative-average-order`(vi). -/
private theorem exists_local_quotient (hG : G.LieInput) (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {P : Config N S.size}
      {U : GField G S.size} {A H : Form1 N S.size} {k ω : Site S.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : ℝ}, 0 ≤ t → t ≤ ρ →
      IsComplexMoveOn G ρ t (S.spacing i) (S.bondCells hi b) U A H k P →
      (∀ x ∈ S.bondCells hi b, ‖(ω x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t) →
      ‖(S.complexAverage i hi P b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 →
      ‖(↑(S.complexAverage i hi P b.1 b.2)⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 →
      ‖(↑(S.complexAverage i hi ((moveC P ((S.spacing 0 : ℂ) • H)).gauge ω) b.1 b.2 *
        (S.complexAverage i hi P b.1 b.2)⁻¹) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * t := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1,1,one_pos,one_pos,fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨c,K,hc,hK,havg⟩ := exists_complexAverage_moveC_moveC_eq hG G.isClosed_mats hL
  let ρ := min (c / 2) (1 / 4 / (1 + 4 * (4 * K)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρc : ρ ≤ c / 2 := min_le_left _ _
  refine ⟨ρ,16 * (1 + 4 * (4 * K)),hρ,by positivity,?_⟩
  intro S hS hmT i hi b P U A H k ω t ht htρ h hω hM hI
  have hH := h.adF1_inv hG (S.spacing_pos i).le
  obtain ⟨Y,_,hY,eY⟩ := havg (by unfold Scales.blockRadius; rw [hS]) hmT (hn := hi)
    (U := U) (A := (S.spacing 0 : ℂ) • A)
    (H := (S.spacing 0 : ℂ) • AdF1 (fun x ↦ (k x)⁻¹) H) (b := b) (α := ρ) (t := 2 * t)
    hρ.le (by linarith) (by linarith)
    ((Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hρ.le).2 h.plaq_le)
    (fun d hd ↦ ⟨GaugeGroup.ofReal_smul_mem_lieC (h.base_le d hd).1 _,
      GaugeGroup.ofReal_smul_mem_lieC (hH d hd).1 _⟩)
    (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
      (h.base_le (ν,x) (mem_bondsIn.2 ⟨hx,hx'⟩)).2.trans (by linarith))
    (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
      (hH (ν,x) (mem_bondsIn.2 ⟨hx,hx'⟩)).2)
  have hmove : EqOnBondsIn (S.bondCells hi b) (moveC P ((S.spacing 0 : ℂ) • H))
      ((moveC (moveC U.toConfig ((S.spacing 0 : ℂ) • A))
        ((S.spacing 0 : ℂ) • AdF1 (fun x ↦ (k x)⁻¹) H)).gauge k) := fun d hd ↦ by
    rw [← moveC_gauge_smul_adF1, adF1_adF1_inv, moveC, moveC, h.eqOn d hd]
  let y := (S.cells i hi).centre b.2
  have hy : y ∈ S.bondCells hi b := S.centre_mem_bondCells_left hi b
  have hrel : S.complexAverage i hi (moveC P ((S.spacing 0 : ℂ) • H)) b.1 b.2 =
      expU (Complex.I • Ad (k y) Y) * S.complexAverage i hi P b.1 b.2 := by
    rw [Scales.complexAverage_congr hmove, Scales.complexAverage_gauge, Config.gauge, eY,
      Scales.complexAverage_congr h.eqOn, Scales.complexAverage_gauge, Config.gauge,
      ← Ad_smul, ← expU_conj]
    unfold y
    group
  rw [Scales.complexAverage_gauge,Config.gauge,hrel]
  exact norm_gauged_quotient (by positivity)
    ((le_div_iff₀' (by positivity)).1 (htρ.trans (min_le_right _ _))) hM hI (hω y hy)
    (hω _ (S.centre_mem_bondCells_right hi b))
    (((h.gauge_le y hy Y).1).trans (by linarith))

/-- `eq:chain-boundary-difference` in the two blocks. The function `q`
bounds the sum in `eq:chain-far-configuration-bound` without its derivative
term. It may be that sum itself. The function `r` is the exponential
`exp (-δ_f d(x, 𝒵))`. -/
theorem exists_chain_boundary_difference (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)} {U V : GField G S.size} {α t s : ℝ},
      0 ≤ α → α ≤ c → 0 ≤ t → 0 ≤ s → t + s ≤ c →
      SupportField.restrict W U ∈ regularFields D W hG α →
      SupportField.restrict W V ∈ regularFields D W hG α →
      ∀ {P Q : Config N S.size}, D.IsMovedConfig U t s P → D.IsMovedConfig V t s Q →
      ∀ {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)},
      b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ W →
      ∀ {H : Form1 N S.size} {ω : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      EqOnBondsIn (S.bondCells hi b) Q ((moveC P ((S.spacing 0 : ℂ) • H)).gauge ω) →
      (∀ d ∈ bondsIn (S.bondCells hi b), H d.1 d.2 ∈ G.lieC) →
      ∀ (q r : Site S.size → ℝ) {Kf : ℝ}, 0 ≤ Kf →
      (∀ x ∈ S.bondCells hi b, ∀ μ, D.spacingAt x * ‖H μ x‖ +
        ‖(ω x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ q x) →
      (∀ x ∈ S.bondCells hi b, q x ≤ Kf * r x) →
      let T := S.bondCells hi b
      let hT : T.Nonempty := ⟨_, S.centre_mem_bondCells_left hi b⟩
      ‖(↑(S.complexAverage i hi Q b.1 b.2 * (S.complexAverage i hi P b.1 b.2)⁻¹) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * T.sup' hT q ∧
        K * T.sup' hT q ≤ K * Kf * T.sup' hT r := by
  obtain ⟨c,hc,havg⟩ := exists_average_norms hG L
  obtain ⟨ρ,K,hρ,hK,hsmall⟩ := exists_local_quotient hG L
  rcases Nat.eq_zero_or_pos L with hL|hL
  · exact ⟨1,1,one_pos,one_pos,fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  let B := max K (5 / ρ)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  refine ⟨min c (min (1 / 4) (ρ / (L : ℝ) ^ 2)), B * L, by positivity, by positivity, ?_⟩
  intro S hS hmT e R he D hRM W U V α t s hα ha ht hs hts hU hV P Q hP hQ i hi b hb hbW
    H ω hrel hH q r Kf hKf hq hr T hT
  simp only [le_min_iff] at ha hts
  obtain ⟨_,hm,hm'⟩ := havg hS hmT D hRM hα ha.1 ht hs hts.1 hU hP hi hb hbW
  obtain ⟨_,hn,_⟩ := havg hS hmT D hRM hα ha.1 ht hs hts.1 hV hQ hi hb hbW
  let a := T.sup' hT q
  have hqa (x) (hx : x ∈ T) (μ) := (hq x hx μ).trans (le_sup' q hx)
  have hω (x) (hx : x ∈ T) : ‖(ω x : Mat) - 1‖ ≤ a :=
    (le_add_of_nonneg_left (mul_nonneg (D.spacingAt_pos x).le (norm_nonneg _))).trans
      (hqa x hx 0)
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans (hω _ (S.centre_mem_bondCells_left hi b))
  have hLa : a ≤ L * a := le_mul_of_one_le_left ha₀ hL₁
  constructor
  swap
  · rw [mul_assoc (B * L) Kf]
    exact mul_le_mul_of_nonneg_left ((sup'_le_iff hT q).2 fun x hx ↦
      (hr x hx).trans (mul_le_mul_of_nonneg_left (le_sup' r hx) hKf)) (by positivity)
  rw [mul_assoc B]
  change _ ≤ B * (L * a)
  by_cases hsm : L * a ≤ ρ
  swap
  · have h₅ : 5 ≤ B * (L * a) :=
      (div_le_iff₀ hρ).1 (le_max_right K (5 / ρ)) |>.trans (by gcongr; linarith)
    refine le_trans ?_ h₅
    rw [Units.val_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have hh := (norm_mul_le _ _).trans (mul_le_mul hn hm' (norm_nonneg _) zero_le_two)
    linarith only [hh]
  obtain ⟨A,k,hAk,hA,_,hk⟩ := hP.exists_form
  have hpla := D.plaqLeOnBlocks_extend_of_mem_regularFields hRM hα hU U hi hb hbW
  rw [SupportField.extend_restrict, hS] at hpla
  have htρ : S.L * t ≤ ρ := by
    rw [hS]
    calc
      _ ≤ (L : ℝ) ^ 2 * (t + s) := by gcongr <;> [exact le_self_pow₀ hL₁ (by decide); linarith]
      _ ≤ _ := (le_div_iff₀' (by positivity)).1 hts.2.2
  have hnA := Scales.normLeOnBlocks_spacing_smul_iff.1
    (D.normLeOnBlocks_of_mem_bondsMeeting hRM hA hi hb)
  have hmove : IsComplexMoveOn G ρ (L * a) (S.spacing i) T U A H k P := by
    refine ⟨(Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hρ.le).1
      (hpla.mono ((le_div_iff₀' (by positivity)).1 ha.2.2)),
      fun d _ ↦ hAk.eq_gauge_moveC d (by simp), ?_, ?_,
      fun z _ ↦ Subgroup.mem_sup_left (hAk.gauge_mem_complexified z), ?_⟩
    · intro d hd
      exact ⟨hAk.mem_lieC _ _, (hnA d.1 d.2 (mem_bondsIn.1 hd).1 (mem_bondsIn.1 hd).2).trans htρ⟩
    · intro d hd
      have hx := (mem_bondsIn.1 hd).1
      have hΩ := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hb hx
      have hsc := (D.toDomSeq.mem_iff d.2 _).1 (D.mem_toDomSeq_Ω.2 hΩ)
      have hsp : S.spacing i ≤ L * D.spacingAt d.2 := by
        refine (S.spacing_monotone (by omega : i ≤ i - 1 + 1)).trans ?_
        rw [S.spacing_succ,hS]
        exact mul_le_mul_of_nonneg_left (S.spacing_monotone hsc) (Nat.cast_nonneg _)
      refine ⟨hH d hd, (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (hqa d.2 hx d.1)) (Nat.cast_nonneg _)
    · intro z _ X
      have hk' := Units.norm_mul_norm_inv_le_two
        (le_of_eq (norm_one : ‖(1 : Mat)‖ = 1)) (k z) ((hk z).trans (by linarith only [ht,hts.2.1]))
      have hh := mul_le_mul_of_nonneg_right hk' (norm_nonneg X)
      constructor
      · exact (GroupMean.norm_Ad_le _ _).trans (by linarith only [hh])
      · refine (GroupMean.norm_Ad_le _ _).trans ?_
        rw [inv_inv]
        linarith only [hh]
  rw [Scales.complexAverage_congr hrel]
  exact (hsmall hS hmT (by positivity) hsm hmove
    (fun x hx ↦ (hω x hx).trans hLa) hm hm').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end CoreLean.WilsonLoop.ChainBoundaryField

end
