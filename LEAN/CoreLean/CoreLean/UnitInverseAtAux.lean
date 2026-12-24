module

public import CoreLean.UnitInverseRefInv

@[expose] public section

/-! # `lem:unit-inverse-walks`(i) at a given pair: the auxiliary statements

BALABAN_CORE.tex, l. 10757–10763.

* `adm_QGam_of_QGam'`: a pair admissible for `𝔔'_Γ` on a set is admissible for `𝔔_Γ` there, since `𝔔'_Γ` differs from
  `𝔔_Γ` only at the radius `R_W`, where `𝔔_Γ` is the set of all pairs (`R_W ∉ {0, R_X}`).
* `tsum_val_lieC`: a summable series of operators with `π𝒦_ι = 𝒦_ι` has its values in `𝔤^c`.
* `shift_inv_lie`: an inverse of the shifted operator `F'_□ = 1_{S_□}(Γ_sπ + x + (1 − π))1_{S_□}` with `Γ_s` valued in
  `𝔤^c` maps the `𝔤^c`-valued functions to such functions: with `g = Γμ`,
  `μ(c) = (Γ_sπg)(c) + xg(c) + g(c) − πg(c)` on `S_□`, so `(x + 1)g(c) = μ(c) − (Γ_sπg)(c) + πg(c) ∈ 𝔤^c`.
* `F_eq_FSqG`: on the `𝔤^c`-valued functions `F^U_□ = 1_{S_□}(x + Γ_s)1_{S_□}` and `F'_□` agree.
* `trunc_entry_le_bd`: the entries of `1_{B}(𝒦 − Σ_{ι ∈ s}𝒦_ι)1_B` at `c, c' ∈ B` are at most
  `N_𝒟Bτe^{-δd(c₋, c'₋)/2}` if every term `ι ∉ s` has the entries `b_ιτe^{-δd_ω/2}` there (the form in which
  `UnitInverseWalksStatementT` gives `eq:unit-long-terms`); the argument of `trunc_entry_le_gen`.
* `shiftC_act`, `projD_act`, `projD_restr`: `x + (1 − π)` and `π` commute with `Ad_u`, `u ∈ G^c`, and `π` with `1_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet
  SmallFieldBlocks SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}
  (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

omit [NeZero N] in
/-- **A pair admissible for `𝔔'_Γ` is admissible for `𝔔_Γ`** on the same set, if `R_W ∉ {0, R_X}`. -/
lemma adm_QGam_of_QGam' {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW RX n : ℕ}
    {ccube cE cGam cGam' : ℝ} (h0 : RW ≠ 0) (hX : RW ≠ RX) {Y : Set (Site (SequenceAverages.N0 S))}
    {Φ : Quad S N} (h : Admissible hD RW (QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam') Y Φ) :
    Admissible hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) Y Φ := by
  intro q r hq hr hsub
  have h1 := h q r hq hr hsub
  unfold QGam' at h1
  by_cases hc : r = RW ∧ (q.1 : ℕ) = n
  · rw [hc.1]
    simp only [QGam, QY, h0, hX, if_false]
    exact Set.mem_univ _
  · rwa [if_neg hc] at h1

/-- **A series of operators fixed by `π` on the left has its values in `𝔤^c`.** -/
lemma tsum_val_lieC {ι : Type*} {K : ι → Dat} (hπ : ∀ i, (projD hG S).comp (K i) = K i) (hs : Summable K)
    (f : LBond S → Mat) (c : LBond S) : (∑' i, K i) f c ∈ G.lieC := by
  have e : (projD hG S).comp (∑' i, K i) = ∑' i, K i := by
    have h := ((ContinuousLinearMap.compL ℂ (LBond S → Mat) (LBond S → Mat) (LBond S → Mat))
      (projD hG S)).map_tsum hs
    simp only [ContinuousLinearMap.compL_apply] at h
    rw [h]
    exact tsum_congr hπ
  rw [← e, ContinuousLinearMap.comp_apply, projD_apply]
  exact proj_mem hG _

/-- **The inverse of the shifted operator preserves the `𝔤^c`-valued functions.** -/
lemma shift_inv_lie (Sq : Set (LBond S)) (Γs Γ : Dat) {x : ℝ} (hx : 0 ≤ x) (hΓs : ∀ f c, Γs f c ∈ G.lieC)
    (h1 : (FSqG hG Sq Γs x).comp Γ = restrBonds Sq) (h4 : (restrBonds Sq).comp Γ = Γ)
    (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lieC) (c : LBond S) : Γ μ c ∈ G.lieC := by
  set g := Γ μ with hgdef
  have hg : restrBonds Sq g = g := by
    rw [hgdef, ← ContinuousLinearMap.comp_apply, h4]
  have hF : FSqG hG Sq Γs x g = restrBonds Sq μ := by
    rw [hgdef, ← ContinuousLinearMap.comp_apply, h1]
  by_cases hc : c ∈ Sq
  · have e := congrFun hF c
    rw [FSqG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hg, restr_apply, restr_apply,
      if_pos hc, if_pos hc] at e
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, projD_apply] at e
    have hx1 : ((x : ℂ) + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hkey : g c = ((x : ℂ) + 1)⁻¹ • (μ c - Γs (projD hG S g) c + piProj hG (g c)) := by
      rw [eq_inv_smul_iff₀ hx1, ← e]
      rw [add_smul, one_smul]
      abel
    rw [hkey]
    refine (GaugeGroup.mem_lieCSubmodule hG).1 ((GaugeGroup.lieCSubmodule hG).smul_mem _ ?_)
    refine add_mem (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hμ c))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hΓs _ _))) ((GaugeGroup.mem_lieCSubmodule hG).2 (proj_mem hG _))
  · have e := congrFun hg c
    rw [restr_apply, if_neg hc] at e
    rw [← e]
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

/-- `π1_T f = 1_T f` for a `𝔤^c`-valued `f`. -/
lemma projD_restr_of_lie (Sq : Set (LBond S)) (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lieC) :
    projD hG S (restrBonds Sq μ) = restrBonds Sq μ := by
  funext c
  rw [projD_apply, restr_apply]
  split_ifs
  · exact proj_of_mem hG (hμ c)
  · exact proj_of_mem hG ((GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _))

/-- **On the `𝔤^c`-valued functions `F^U_□` and the shifted operator agree.** -/
lemma F_eq_FSqG (Sq : Set (LBond S)) (Γs : Dat) (x : ℝ) (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lieC) :
    (restrBonds Sq).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γs).comp (restrBonds Sq)) μ =
      FSqG hG Sq Γs x μ := by
  have hp := projD_restr_of_lie hG Sq μ hμ
  simp only [FSqG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply, hp, sub_self, add_zero]
  rw [add_comm]

/-- `π` commutes with `Ad_u`, `u ∈ G^c`. -/
lemma projD_act (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ y, u y ∈ G.complexified) (f : LBond S → Mat) :
    projD hG S ((dataKind S).act u f) = (dataKind S).act u (projD hG S f) := by
  funext c
  simp only [projD_apply, dataKind]
  exact piProj_Ad hG (hu _) _

/-- `x + (1 − π)` commutes with `Ad_u`, `u ∈ G^c`. -/
lemma shiftC_act (x : ℝ) (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ y, u y ∈ G.complexified)
    (f : LBond S → Mat) :
    (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)) ((dataKind S).act u f) =
      (dataKind S).act u ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)) f) := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sub_apply, projD_act hG u hu f]
  show _ = actL u _
  rw [map_add, map_smul, map_sub]
  rfl

/-- `π` commutes with `1_T`. -/
lemma projD_restr (T : Set (LBond S)) (f : LBond S → Mat) :
    projD hG S (restrBonds T f) = restrBonds T (projD hG S f) := by
  funext c
  rw [projD_apply, restr_apply, restr_apply]
  split_ifs
  · rfl
  · simpa using proj_smul hG 0 (0 : Mat)

section Trunc

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {I : Type*} {ω : I → RWalk hD RW}
  {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

omit hG in
/-- **The entries of the long terms on a set of bonds**, from the bounds `b_ιτe^{-δd_ω/2}` of the terms `ι ∉ s`. -/
theorem trunc_entry_le_bd (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (s : Set I) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (Kop : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hexp : IsWalkExpansion K Φ Kop) (Bq : Set (LBond S)) (c c' : LBond S) (hc : c ∈ Bq) (hc' : c' ∈ Bq)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hlong : ∀ ι, ι ∉ s → ∀ Z, ‖entry (K ι Φ) c c' Z‖ ≤
      b ι * τ * Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) (Z : Mat) :
    ‖entry ((restrBonds Bq).comp (Kop.comp (restrBonds Bq)) -
      (restrBonds Bq).comp ((∑' t : s, K t.1 Φ).comp (restrBonds Bq))) c c' Z‖ ≤
      countND RW * B * τ * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsumall : Summable fun ι => K ι Φ := family_clm_summable hRM hδ hK Φ hΦ
  have hs1 : Summable fun t : s => K t.1 Φ := hsumall.subtype (· ∈ s)
  have hs2 : Summable fun t : (sᶜ : Set I) => K t.1 Φ := hsumall.subtype (· ∈ sᶜ)
  have hKop : Kop = (∑' t : s, K t.1 Φ) + ∑' t : (sᶜ : Set I), K t.1 Φ := by
    rw [Summable.tsum_add_tsum_compl (f := fun ι => K ι Φ) (s := s) hs1 hs2]
    ext1 f
    rw [clm_tsum_apply hsumall]
    exact ((hexp f).tsum_eq).symm
  have hEq : (restrBonds Bq).comp (Kop.comp (restrBonds Bq)) -
      (restrBonds Bq).comp ((∑' t : s, K t.1 Φ).comp (restrBonds Bq)) =
      (restrBonds Bq).comp ((∑' t : (sᶜ : Set I), K t.1 Φ).comp (restrBonds Bq)) := by
    rw [hKop, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, add_sub_cancel_left]
  rw [hEq]
  have hsingle : restrBonds Bq (Pi.single c' Z) = Pi.single c' Z := by
    funext c''
    rw [restr_apply]
    split_ifs with h
    · rfl
    · have hne : c'' ≠ c' := fun he => h (he ▸ hc')
      rw [Pi.single_eq_of_ne hne]
  have hentry : entry ((restrBonds Bq).comp ((∑' t : (sᶜ : Set I), K t.1 Φ).comp (restrBonds Bq))) c c' Z =
      ∑' t : (sᶜ : Set I), entry (K t.1 Φ) c c' Z := by
    unfold entry
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsingle, restr_apply, if_pos hc,
      clm_tsum_apply hs2, Pi.tsum_apply (clm_summable_apply hs2 (Pi.single c' Z))]
  rw [hentry]
  set X0 := τ * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ with hX0
  have hX00 : 0 ≤ X0 := mul_nonneg (mul_nonneg hτ (Real.exp_pos _).le) (norm_nonneg Z)
  set PK := pointKeys hD (RW := RW) (cm c) with hPK
  have hterm : ∀ t : (sᶜ : Set I),
      ‖entry (K t.1 Φ) c c' Z‖ ≤ (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 := by
    intro t
    have hadm : Admissible hD RW 𝔔 (ω t.1).X Φ := hΦ.mono (Set.subset_univ _)
    by_cases hk : (ω t.1).key ∈ PK
    · rw [if_pos hk]
      have hdF := dF_le_dist (ω t.1) (cm c) (cm c')
      have hexp' : Real.exp (-(δ / 2 * (ω t.1).dist (cm c) (cm c'))) ≤ Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖entry (K t.1 Φ) c c' Z‖
          ≤ b t.1 * τ * Real.exp (-(δ / 2 * (ω t.1).dist (cm c) (cm c'))) * ‖Z‖ := hlong t.1 t.2 Z
        _ ≤ b t.1 * τ * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (mul_nonneg (hK.b_nonneg _) hτ))
            (norm_nonneg Z)
        _ = b t.1 * X0 := by rw [hX0]; ring
    · rw [if_neg hk, zero_mul]
      have hnot : cm c ∉ enl (ω t.1).first.1 ((ω t.1).first.2 + 4) := fun h =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω t.1).mem _ (ω t.1).first_mem).1, h⟩)
      rw [entry_eq_zero_of_first hRM hK t.1 Φ hadm c c' Z hnot, norm_zero]
  have hsumb : Summable fun t : (sᶜ : Set I) => b t.1 := (b_summable hK).subtype (· ∈ sᶜ)
  have hind : Summable fun t : (sᶜ : Set I) => (if (ω t.1).key ∈ PK then b t.1 else 0) :=
    Summable.of_nonneg_of_le (fun t => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun t => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun t : (sᶜ : Set I) => ‖entry (K t.1 Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun t => norm_nonneg _) hterm (hind.mul_right X0)
  have hindle : ∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    have h := sum_point_le (hD := hD) hK hsep hB (cm c)
      ((u.filter fun t => (ω t.1).key ∈ PK).map (Function.Embedding.subtype _)) (by
        intro ι hι
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hι
        exact (Finset.mem_filter.mp ht).2)
    rwa [Finset.sum_map] at h
  calc ‖∑' t : (sᶜ : Set I), entry (K t.1 Φ) c c' Z‖ ≤ ∑' t : (sᶜ : Set I), ‖entry (K t.1 Φ) c c' Z‖ :=
        norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 :=
        hnorms.tsum_le_tsum hterm (hind.mul_right X0)
    _ = (∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX00
    _ = _ := by rw [hX0]; ring

end Trunc

end WalkFamilies
end CoreLean

end
