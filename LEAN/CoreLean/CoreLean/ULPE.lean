module

public import CoreLean.ULPD
public import CoreLean.ParametrixTerms
public import CoreLean.UnitInverseAt

@[expose] public section

/-!
# `lem:unit-localised-positivity`(i): the three bounds

On a sequence of domains, for a set `S` of bonds of one layer, with `‖·‖₂` the Hilbert–Schmidt pairing of the functions on
`S`:
* `ulp_cube`: at a cube `□` with `S_□ ≠ ∅`, `Re⟨ν, Γ_Jν⟩ ≥ (5/8)γ_f‖ν‖²` for the functions `ν` on `S_□` with values in
  `𝔤^c`, from `Re⟨ν, F^U_□ν⟩ ≥ (3/4)γ_f‖ν‖²` (`eq:unit-local-positivity`) and the entries
  `‖E_□[c, c']Z‖ ≤ ε_Ee^{-δd/2}‖Z‖` of `E_□ = 1_{S_□}Γ_J1_{S_□} - F^U_□` with `√Nε_E·4c₁(½, δ/2) ≤ γ_f/8`
  (`eq:unit-inverse-conditions`);
* `ulp_small_part`: `|⟨μ, Γ'_{K'}μ⟩| ≤ (γ_f/8)‖μ‖²` from the entries `N_𝒟C_Iγe^{-δ_Id}` (`eq:localised-entries`) and
  `√NN_𝒟C_Iγ·4c₁(½, δ_I) ≤ γ_f/8`;
* `ulp_dc`: the double commutators of `Γ_J` with the functions `h̄_□` have `|·| ≤ (γ_f/8)‖μ‖²`, from the entries
  `N_𝒟C_Ue^{-δ_Ud}` of `Γ_J`, `hW_sq_sum_le`, `dc_weight_le`, and the first condition of
  `eq:localised-positivity-conditions`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **The bound at one cube.** -/
theorem ulp_cube (Sq : Set (LBond S)) (A Γs : Dat) {γf εE δ K₀ : ℝ} (hεE : 0 ≤ εE)
    (hF : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lieC) → (∀ c, c ∉ Sq → ν c = 0) →
      3 / 4 * γf * ∑ c, hs2 (ν c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq),
        ntr ((ν c)ᴴ * ((restrBonds Sq).comp ((((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γs).comp
          (restrBonds Sq))) ν c)).re)
    (hE : ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry (A - Γs) c c' Z‖ ≤ εE * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hrow : ∀ c ∈ Sq, ∑ c' ∈ Finset.univ.filter (· ∈ Sq), Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) ≤ K₀)
    (hsmall : Real.sqrt N * (εE * K₀) ≤ γf / 8) (ν : LBond S → Mat) (hνL : ∀ c, ν c ∈ G.lieC)
    (hν : ∀ c, c ∉ Sq → ν c = 0) :
    5 / 8 * γf * ∑ c, hs2 (ν c) ≤
      (∑ c ∈ Finset.univ.filter (· ∈ Sq), ntr ((ν c)ᴴ * A ν c)).re := by
  set R := Finset.univ.filter (· ∈ Sq) with hRdef
  have hνR : ∀ c ∉ R, ν c = 0 := fun c hc => hν c (fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hrestr : restrBonds Sq ν = ν := by
    funext c
    rw [restr_apply]
    split_ifs with h
    · rfl
    · exact (hν c h).symm
  -- `⟨ν, F^U_□ν⟩ = ⟨ν, Γ_sν⟩` on `S_□`
  have hFeq : ∀ c ∈ R, ((restrBonds Sq).comp ((((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γs).comp
      (restrBonds Sq))) ν c = Γs ν c := fun c hc => by
    have hcS : c ∈ Sq := (Finset.mem_filter.1 hc).2
    simp only [ContinuousLinearMap.comp_apply, hrestr, Complex.ofReal_zero, zero_smul, zero_add]
    rw [restr_apply]
    simp only [hcS, ↓reduceIte]
  have hsplit : ∑ c ∈ R, ntr ((ν c)ᴴ * A ν c) = ∑ c ∈ R, ntr ((ν c)ᴴ * Γs ν c) +
      ∑ c ∈ R, ∑ c' ∈ R, ntr ((ν c)ᴴ * entryL (A - Γs) c c' (ν c')) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : A ν c = Γs ν c + (A - Γs) ν c := by simp
    rw [e, Matrix.mul_add, ntr_add', apply_eq_sum_entry_supp (A - Γs) R ν hνR c, Matrix.mul_sum, ntr_sum]
    simp only [entryL_apply]
  -- the long terms
  have hrow' : ∀ c ∈ R, ∑ c' ∈ R, εE * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) ≤ εE * K₀ := fun c hc => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow c (Finset.mem_filter.1 hc).2) hεE
  have hcol' : ∀ c' ∈ R, ∑ c ∈ R, εE * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) ≤ εE * K₀ := fun c' hc' => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (Finset.sum_congr rfl fun c _ => ?_)).trans
      (hrow c' (Finset.mem_filter.1 hc').2)) hεE
    rw [S.dF_comm]
  have hlong : ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((ν c)ᴴ * entryL (A - Γs) c c' (ν c'))‖ ≤
      Real.sqrt N * (εE * K₀) * ∑ c ∈ R, hs2 (ν c) :=
    kernel_pair_le R (fun c c' => entryL (A - Γs) c c') (fun c c' => εE *
      Real.exp (-(δ / 2 * S.dF (cm c) (cm c')))) (fun c c' => mul_nonneg hεE (Real.exp_pos _).le)
      (fun c hc c' hc' Z => by
        rw [entryL_apply]; exact hE c (Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').2 Z)
      hrow' hcol' ν
  have hsum : ∑ c, hs2 (ν c) = ∑ c ∈ R, hs2 (ν c) := sum_hs2_filter Sq ν hν
  have hF' : 3 / 4 * γf * ∑ c ∈ R, hs2 (ν c) ≤ (∑ c ∈ R, ntr ((ν c)ᴴ * Γs ν c)).re := by
    have e1 : ∑ c ∈ R, ntr ((ν c)ᴴ * ((restrBonds Sq).comp ((((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ
        (LBond S → Mat) + Γs).comp (restrBonds Sq))) ν c) = ∑ c ∈ R, ntr ((ν c)ᴴ * Γs ν c) :=
      Finset.sum_congr rfl fun c hc => by rw [hFeq c hc]
    rw [← e1, ← hsum]
    exact hF ν hνL hν
  rw [hsplit, Complex.add_re, hsum]
  have h2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hlong)
  have hS0 : 0 ≤ ∑ c ∈ R, hs2 (ν c) := Finset.sum_nonneg fun c _ => hs2_nonneg _
  have h3 : Real.sqrt N * (εE * K₀) * ∑ c ∈ R, hs2 (ν c) ≤ γf / 8 * ∑ c ∈ R, hs2 (ν c) :=
    mul_le_mul_of_nonneg_right hsmall hS0
  linarith

/-- **The part of the second entry**: `|⟨μ, Γ'μ⟩| ≤ (γ_f/8)‖μ‖²` on a set `R` of bonds. -/
theorem ulp_small_part (R : Finset (LBond S)) (A' : Dat) {γf εI δI K₀ : ℝ} (hεI : 0 ≤ εI)
    (hE : ∀ c c' Z, ‖entry A' c c' Z‖ ≤ εI * Real.exp (-(δI * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hrow : ∀ c ∈ R, ∑ c' ∈ R, Real.exp (-(δI * S.dF (cm c) (cm c'))) ≤ K₀)
    (hsmall : Real.sqrt N * (εI * K₀) ≤ γf / 8) (μ : LBond S → Mat) :
    ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * entryL A' c c' (μ c'))‖ ≤ γf / 8 * ∑ c ∈ R, hs2 (μ c) := by
  have hrow' : ∀ c ∈ R, ∑ c' ∈ R, εI * Real.exp (-(δI * S.dF (cm c) (cm c'))) ≤ εI * K₀ := fun c hc => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow c hc) hεI
  have hcol' : ∀ c' ∈ R, ∑ c ∈ R, εI * Real.exp (-(δI * S.dF (cm c) (cm c'))) ≤ εI * K₀ := fun c' hc' => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (Finset.sum_congr rfl fun c _ => ?_)).trans (hrow c' hc')) hεI
    rw [S.dF_comm]
  have h := kernel_pair_le R (fun c c' => entryL A' c c') (fun c c' => εI *
    Real.exp (-(δI * S.dF (cm c) (cm c')))) (fun c c' => mul_nonneg hεI (Real.exp_pos _).le)
    (fun c _ c' _ Z => by rw [entryL_apply]; exact hE c c' Z) hrow' hcol' μ
  have hS0 : 0 ≤ ∑ c ∈ R, hs2 (μ c) := Finset.sum_nonneg fun c _ => hs2_nonneg _
  calc _ ≤ Real.sqrt N * (εI * K₀) * ∑ c ∈ R, hs2 (μ c) := h
    _ ≤ γf / 8 * ∑ c ∈ R, hs2 (μ c) := mul_le_mul_of_nonneg_right hsmall hS0

/-- **The double commutators**: `|Σ_{c,c'}½Σ_□(h̄_□(c) - h̄_□(c'))²⟨μ(c), Γ_J[c, c']μ(c')⟩| ≤ (γ_f/8)‖μ‖²` over the
bonds of a set `Sset` of one layer, if the entries of `Γ_J` are at most `N_𝒟C_Ue^{-δ_Ud}` and
`96√NN_𝒟²(C_hL)²C_Uc₁(½, ½δ_U) ≤ γ_fδ_U²M_w²` (the first condition of `eq:localised-positivity-conditions`, with
`C_hL = C_{pu}L²·L`). -/
theorem ulp_dc {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (Sset : Set (LBond S)) (n : ℕ) (hRn : ∀ c ∈ Sset, c.1.1 = n) (A : Dat) {CU δU γf : ℝ} (hCU : 0 ≤ CU)
    (hδU : 0 < δU)
    (hent : ∀ c c' Z, ‖entry A c c' Z‖ ≤ countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hc2 : 96 * Real.sqrt N * countND RW ^ 2 * (Cpu S.L * (S.L : ℝ) ^ 2 * S.L) ^ 2 * CU *
      (S.toContSeq).c1 (1 / 2) (δU / 2) ≤ γf * δU ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 2) (μ : LBond S → Mat) :
    ‖∑ c ∈ Finset.univ.filter (· ∈ Sset), ∑ c' ∈ Finset.univ.filter (· ∈ Sset),
      ((1 / 2 * ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        (hWDir S hM hR hD q.1 (cm c) - hWDir S hM hR hD q.1 (cm c')) ^ 2 : ℝ) : ℂ) *
        ntr ((μ c)ᴴ * entryL A c c' (μ c'))‖ ≤
      γf / 8 * ∑ c ∈ Finset.univ.filter (· ∈ Sset), hs2 (μ c) := by
  set R := Finset.univ.filter (· ∈ Sset) with hRdef
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hMw : 0 < (S.L : ℝ) ^ S.mM := by positivity
  set Λ₀ := Cpu S.L * (S.L : ℝ) ^ 2 * S.L / (S.L : ℝ) ^ S.mM with hΛ₀
  set w : LBond S → LBond S → ℝ := fun c c' => 1 / 2 * ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    (hWDir S hM hR hD q.1 (cm c) - hWDir S hM hR hD q.1 (cm c')) ^ 2 with hw
  have hw0 : ∀ c c', 0 ≤ w c c' := fun c c' => by
    simp only [hw]; positivity
  set kc : ℝ := 3 * countND RW ^ 2 * CU * Λ₀ ^ 2 / δU ^ 2 with hkc
  have hkc0 : 0 ≤ kc := by positivity
  -- the weights of the entries
  have hwk : ∀ c c', w c c' * (countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c')))) ≤
      kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) := fun c c' => by
    have h1 := hW_sq_sum_le (hD := hD) hsep c c'
    have e : Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM = Λ₀ * S.dF (cm c) (cm c') := by
      rw [hΛ₀]; ring
    rw [e] at h1
    have h2 : w c c' ≤ 1 / 2 * (2 * countND RW * (Λ₀ * S.dF (cm c) (cm c')) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 := dc_weight_le (ND := countND RW) hCU hδU (S.dF_nonneg (cm c) (cm c')) (Λ₀ := Λ₀)
    calc w c c' * (countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c'))))
        ≤ 1 / 2 * (2 * countND RW * (Λ₀ * S.dF (cm c) (cm c')) ^ 2) *
          (countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c')))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) := h3
  -- the kernel
  let e : LBond S → LBond S → Mat →L[ℂ] Mat := fun c c' => ((w c c' : ℝ) : ℂ) • entryL A c c'
  have he : ∀ c c' Z, ‖e c c' Z‖ ≤ kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ := fun c c' Z => by
    show ‖((w c c' : ℝ) : ℂ) • entryL A c c' Z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 c c'), entryL_apply]
    calc w c c' * ‖entry A c c' Z‖ ≤ w c c' * (countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖) :=
          mul_le_mul_of_nonneg_left (hent c c' Z) (hw0 c c')
      _ = w c c' * (countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c')))) * ‖Z‖ := by ring
      _ ≤ kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (hwk c c') (norm_nonneg Z)
  -- the row sums
  have hrs : ∀ c ∈ R, ∑ c' ∈ R, Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) ≤
      4 * (S.toContSeq).c1 (1 / 2) (δU / 2) := fun c hc => by
    refine le_trans (Finset.sum_le_sum fun c' _ => ?_) (row_sum_dF Sset n hRn hRM (half_pos hδU) hr1 c
      (Finset.mem_filter.1 hc).2)
    refine Real.exp_le_exp.2 ?_
    have := S.dF_nonneg (cm c) (cm c')
    nlinarith
  have hrow' : ∀ c ∈ R, ∑ c' ∈ R, kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) ≤
      kc * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2)) := fun c hc => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrs c hc) hkc0
  have hcol' : ∀ c' ∈ R, ∑ c ∈ R, kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) ≤
      kc * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2)) := fun c' hc' => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (Finset.sum_congr rfl fun c _ => ?_)).trans (hrs c' hc')) hkc0
    rw [S.dF_comm]
  have hk := kernel_pair_le R (fun c c' => e c c') (fun c c' => kc * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))))
    (fun c c' => mul_nonneg hkc0 (Real.exp_pos _).le) (fun c _ c' _ Z => he c c' Z) hrow' hcol' μ
  have heq : ∑ c ∈ R, ∑ c' ∈ R, ((w c c' : ℝ) : ℂ) * ntr ((μ c)ᴴ * entryL A c c' (μ c')) =
      ∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c')) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    show _ = ntr ((μ c)ᴴ * (((w c c' : ℝ) : ℂ) • entryL A c c' (μ c')))
    rw [Matrix.mul_smul]
    unfold ntr
    rw [Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq]
  refine hk.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => hs2_nonneg _))
  -- `√N·kc·4c₁ ≤ γ_f/8`

  have hMw2 : 0 < ((S.L : ℝ) ^ S.mM) ^ 2 := by positivity
  have e2 : Λ₀ ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 2 = (Cpu S.L * (S.L : ℝ) ^ 2 * S.L) ^ 2 := by
    rw [hΛ₀, div_pow]; field_simp
  have hgoal : Real.sqrt N * (kc * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2))) * (δU ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 2) =
      12 * (Real.sqrt N * countND RW ^ 2 * (Cpu S.L * (S.L : ℝ) ^ 2 * S.L) ^ 2 * CU *
        (S.toContSeq).c1 (1 / 2) (δU / 2)) := by
    rw [hkc, ← e2]; field_simp; ring
  have hpos : 0 < δU ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_right hpos, hgoal]
  nlinarith only [hc2]

end WalkFamilies
end CoreLean
