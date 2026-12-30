module

public import CoreLean.SA1f
public import CoreLean.SA2b
public import CoreLean.SA2c
public import CoreLean.SA2e

@[expose] public section

/-! # `lem:space-admissible`, SA2f: the size of the second entry on `□̃⁹`

The step "The second entry" of the proof (core l. 11142) for a quadruple `Φ = (e^{iB}U, K, ψ, p)`: if `□̃⁹ ⊂ Z⁻`, the
values of `K` and `ψ` on `Z` and their Hölder quotients with the transports of `U` at the scale `n + 1` and the exponent
`β_d` are at most `g` in the unit `a_{n+1}`, the values of `p` on `□̃⁹` at most `g_p` in the unit `a_j`, and the exponents
of the bonds of `Z` relative to `U` at most `ε`, then the size of `Φ` in `𝔔^γ_v(□)` is at most
`4g + 24L^nεg + g_p`.
* `supIn_scaled_le`, `norm_Yb_le`, `holder_unit_change`, `vxSize_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Transports AverageHolo Set

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `s^k‖f‖_{∞,P} ≤ g` from the bounds at the places. -/
lemma supIn_scaled_le {S : SeqDom} {ι : Type*} [Finite ι] (f : ι → Site (SequenceAverages.N0 S) → Mat)
    (P : ι → Site (SequenceAverages.N0 S) → Prop) {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g)
    (h : ∀ i x, P i x → s * ‖f i x‖ ≤ g) : s * supIn f P ≤ g := by
  rw [mul_comm, ← le_div_iff₀ hs]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨a, ha, rfl⟩
  rw [le_div_iff₀ hs, mul_comm]
  exact h a.1 a.2 ha

/-- The exponent of a bond of `e^{iB}U` relative to `U`, for a bond with both ends in `X`, is bounded by the values of
`B` on the bonds of `X`. -/
lemma norm_Yb_le (G : GaugeGroup N) {n : ℕ} [NeZero n] {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (B : Fin 4 → Site n → Mat) {X : Set (Site n)} {ε : ℝ}
    (hB : ∀ μ x, x ∈ X → x + unit n μ ∈ X → ‖B μ x‖ ≤ ε) (t : Bond n) (h1 : t.site ∈ X) (h2 : t.plus ∈ X) :
    ‖Yb U B t‖ ≤ ε := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simp only [Yb, Bool.false_eq_true, ↓reduceIte, norm_neg]
    have hp : (⟨x, μ, false⟩ : Bond n).plus = x - unit n μ := rfl
    rw [hp] at h2
    rw [SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (hU _ _))]
    exact hB μ _ h2 (by rw [sub_add_cancel]; exact h1)
  · simp only [Yb, ↓reduceIte]
    exact hB μ x h1 h2

/-- **The unit change of a Hölder quotient**: a quotient at the scale `n + 1` with the exponent `β_d` bounded by `g` in
the unit `a_{n+1}` gives the quotient at the scale `j ≤ n` with the exponent `β ≤ β_d` bounded by `g` in the unit
`a_j`, for the pairs at the distance `d ≤ L^j`. -/
lemma holder_unit_change {d Lj L' sj s' β βd g D : ℝ} (hd : 0 < d) (hdL : d ≤ Lj) (hLL : Lj ≤ L') (hβ : 0 ≤ β)
    (hββ : β ≤ βd) (hsj : 0 ≤ sj) (hss : sj ≤ s') (hD : 0 ≤ D) (h : s' ^ 2 * ((d / L') ^ (-βd) * D) ≤ g) :
    sj ^ 2 * ((d / Lj) ^ (-β) * D) ≤ g := by
  have hL' : 0 < L' := hd.trans_le (hdL.trans hLL)
  have hu : 0 < d / L' := div_pos hd hL'
  have hf := holder_factor hd hdL hLL hβ hββ
  have e : (d / Lj) ^ (-β) * D = ((d / Lj) ^ (-β) * (d / L') ^ βd) * ((d / L') ^ (-βd) * D) := by
    rw [Real.rpow_neg hu.le]
    field_simp
  have h0 : 0 ≤ (d / L') ^ (-βd) * D := mul_nonneg (Real.rpow_nonneg hu.le _) hD
  have h1 : 0 ≤ (d / Lj) ^ (-β) * (d / L') ^ βd :=
    mul_nonneg (Real.rpow_nonneg (div_pos hd (hd.trans_le hdL)).le _) (Real.rpow_nonneg hu.le _)
  rw [e]
  calc sj ^ 2 * (((d / Lj) ^ (-β) * (d / L') ^ βd) * ((d / L') ^ (-βd) * D)) ≤
      s' ^ 2 * (1 * ((d / L') ^ (-βd) * D)) := by gcongr
    _ ≤ g := by rw [one_mul]; exact h

lemma squareOffsets_nonneg (μ ν : Fin 4) : ∀ o ∈ squareOffsets μ ν, ∀ ρ, 0 ≤ o ρ := by
  intro o ho ρ
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply] <;>
    (try split_ifs) <;> omega

lemma squareOffsets_le_one {μ ν : Fin 4} (hμν : μ ≠ ν) : ∀ o ∈ squareOffsets μ ν, ∀ ρ, o ρ ≤ 1 := by
  intro o ho ρ
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply] <;>
    (try split_ifs with h1 h2) <;> first | omega | exact absurd (h1.symm.trans h2) hμν

open Classical in
/-- **The size of the second entry on `□̃⁹`** (the step "The second entry" of the proof of `lem:space-admissible`). -/
theorem vxSize_le (G : GaugeGroup N) {S : SeqDom} {n mw : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {RW : ℕ} (hnk : n < S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {qc : Cube (walkSeq S n mw hmw hC) hM hR} (hqc : (toDomainsDirichlet _ hM hR hD).InD qc)
    (hsub : ∀ x ∈ enl qc 9, S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y)
    (Ur : Config N (SequenceAverages.N0 S)) (hUr : ∀ μ x, Ur μ x ∈ G.carrier) (B : Form1 N (SequenceAverages.N0 S))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32) (hLε : 6 * ((S.L : ℝ) ^ n * ε) ≤ 1 / 2)
    (hB : ∀ μ x, x ∈ fineSet S Z → x + unit _ μ ∈ fineSet S Z → ‖B μ x‖ ≤ ε)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (hΦ : Φ.U = moveC Ur B)
    {β βd g gp : ℝ} (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1) (hg0 : 0 ≤ g) (hgp : 0 ≤ gp)
    (hK : ∀ μ ν x, PlaqIn (fineSet S Z) μ ν x → sp S.L S.k (n + 1) ^ 2 * ‖Φ.K μ ν x‖ ≤ g)
    (hKd : ∀ μ x, Φ.K μ μ x = 0)
    (hKh : ∀ μ ν, μ ≠ ν → ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S (squareOffsets μ ν) (squareOffsets_nonempty _ _) x x' ⊆ Z → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ (n + 1) → IsShortest x x' γ →
      sp S.L S.k (n + 1) ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
        ‖Ad (Ur.hol γ) (Φ.K μ ν x') - Φ.K μ ν x‖) ≤ g)
    (hψ : ∀ x, x ∈ fineSet S Z → sp S.L S.k (n + 1) ^ 2 * ‖Φ.ψ x‖ ≤ g)
    (hψh : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Z → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ (n + 1) → IsShortest x x' γ →
      sp S.L S.k (n + 1) ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
        ‖Ad (Ur.hol γ) (Φ.ψ x') - Φ.ψ x‖) ≤ g)
    (hp : ∀ μ x, x ∈ enl qc 9 → x + unit _ μ ∈ enl qc 9 → sp S.L S.k (qc.1 : ℕ) ^ 3 * ‖Φ.p μ x‖ ≤ gp) :
    vxSize qc β Φ ≤ 4 * g + 24 * ((S.L : ℝ) ^ n * ε) * g + gp := by
  have hj : (qc.1 : ℕ) ≤ n := scale_le_of_InD hD hqc
  obtain ⟨hs2, hT⟩ := box_sizes (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (m := 9) (RW := RW)
    S.Lpos hj hnk.le (by omega) hsz S.mM_le
  have hT' : (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (qc.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := hT
  have h2' : 2 * (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (qc.1 : ℕ)) ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := by
    show 2 * (9 + 1) * S.L ^ (mw + (qc.1 : ℕ)) ≤ S.L ^ (S.mT + S.k)
    calc 2 * (9 + 1) * S.L ^ (mw + (qc.1 : ℕ)) ≤ S.L ^ S.mM * S.L ^ (n + 1) := hs2
      _ ≤ S.L ^ S.mT * S.L ^ S.k :=
        Nat.mul_le_mul (Nat.pow_le_pow_right S.Lpos S.mM_le) (Nat.pow_le_pow_right S.Lpos (by omega))
      _ = S.L ^ (S.mT + S.k) := (pow_add _ _ _).symm
  have hball : ∀ y ∈ enl qc 9, ∀ z, dist (S.ef y) z ≤ SequenceAverages.a0 S → z ∈ Z :=
    fun y hy z hz => mem_of_Zm (by omega) hZ (hsub y hy).2 hz
  have hZm : ∀ x ∈ enl qc 9, x ∈ fineSet S Z := fun x hx => (hsub x hx).1
  -- the units
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hspj : 0 < sp S.L S.k (qc.1 : ℕ) := by simp only [sp]; positivity
  have hspjn : sp S.L S.k (qc.1 : ℕ) ≤ sp S.L S.k (n + 1) := by
    simp only [sp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) heta.le
  have hLjn : (S.L : ℝ) ^ (qc.1 : ℕ) ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL1 hj
  have hLε' : 6 * ((S.L : ℝ) ^ (qc.1 : ℕ) * ε) ≤ 1 / 2 :=
    le_trans (by gcongr) hLε
  have hY : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl qc 9 → t.plus ∈ enl qc 9 → ‖Yb Ur B t‖ ≤ ε :=
    norm_Yb_le G hUr B (fun μ x hx hx' => hB μ x (hZm x hx) (hZm _ hx'))
  have hUv : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl qc 9 → t.plus ∈ enl qc 9 → Ur.val t ∈ G.carrier := by
    intro t _ _
    unfold Config.val
    split_ifs
    · exact hUr _ _
    · exact G.carrier.inv_mem (hUr _ _)
  have hβ1 : β ≤ 1 := hββ.trans hβd1
  have hsc : ∀ a : ℝ, 0 ≤ a → sp S.L S.k (qc.1 : ℕ) ^ 2 * a ≤ sp S.L S.k (n + 1) ^ 2 * a := fun a ha => by
    gcongr
  -- `K`
  have hK1 : sp S.L S.k (qc.1 : ℕ) ^ 2 * supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl qc 9)) ≤ g :=
    supIn_scaled_le _ _ (by positivity) hg0 fun i x hx =>
      (hsc _ (norm_nonneg _)).trans (hK i.1 i.2 x ⟨hZm _ hx.1, hZm _ hx.2.1, hZm _ hx.2.2.1, hZm _ hx.2.2.2⟩)
  have hK2 : sp S.L S.k (qc.1 : ℕ) ^ 2 * holdIn (qc.1 : ℕ) Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2)
      (plaqIn (enl qc 9)) (enl qc 9) ≤ g + 12 * ((S.L : ℝ) ^ (qc.1 : ℕ) * ε) * g := by
    rw [hΦ]
    refine holdIn_move_le (S := walkSeq S n mw hmw hC) G (qc.1 : ℕ) Ur B hβ0 hβ1
      (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl qc 9)) (enl qc 9) hg0 hg0 hε0 hε hLε' hUv hY
      (fun i x hx => (hsc _ (norm_nonneg _)).trans
        (hK i.1 i.2 x ⟨hZm _ hx.1, hZm _ hx.2.1, hZm _ hx.2.2.1, hZm _ hx.2.2.2⟩)) ?_
    intro i x x' γ hx hx' hne hd hγ _
    obtain ⟨μ, ν⟩ := i
    by_cases hμν : μ = ν
    · subst hμν
      show sp S.L S.k (qc.1 : ℕ) ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (qc.1 : ℕ)) ^ (-β) *
        ‖Ad (Ur.hol γ) (Φ.K μ μ x') - Φ.K μ μ x‖) ≤ g
      rw [hKd, hKd, show Ad (Ur.hol γ) 0 = 0 by simp [Ad]]
      simpa using hg0
    have hbox := pairBox_sub_of_enl qc 9 hT' h2' hball hx.1 hx'.1 (squareOffsets μ ν)
      (squareOffsets_nonempty _ _) (squareOffsets_nonneg _ _) (squareOffsets_le_one hμν)
    have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    have hdL : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (qc.1 : ℕ) := by exact_mod_cast hd
    have hdn : Blocks.d1 x x' ≤ S.L ^ (n + 1) := hd.trans (Nat.pow_le_pow_right S.Lpos (by omega))
    exact holder_unit_change hd0 hdL (pow_le_pow_right₀ hL1 (by omega)) hβ0 hββ hspj.le hspjn (norm_nonneg _)
      (hKh μ ν hμν x x' γ hbox hne hdn hγ)
  -- `ψ`
  have hψ1 : sp S.L S.k (qc.1 : ℕ) ^ 2 * supIn (fun _ : Unit => Φ.ψ) (siteIn (enl qc 9)) ≤ g :=
    supIn_scaled_le _ _ (by positivity) hg0 fun _ x hx => (hsc _ (norm_nonneg _)).trans (hψ x (hZm _ hx))
  have hψ2 : sp S.L S.k (qc.1 : ℕ) ^ 2 * holdIn (qc.1 : ℕ) Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl qc 9))
      (enl qc 9) ≤ g + 12 * ((S.L : ℝ) ^ (qc.1 : ℕ) * ε) * g := by
    rw [hΦ]
    refine holdIn_move_le (S := walkSeq S n mw hmw hC) G (qc.1 : ℕ) Ur B hβ0 hβ1 (fun _ : Unit => Φ.ψ)
      (siteIn (enl qc 9)) (enl qc 9) hg0 hg0 hε0 hε hLε' hUv hY
      (fun _ x hx => (hsc _ (norm_nonneg _)).trans (hψ x (hZm _ hx))) ?_
    intro _ x x' γ hx hx' hne hd hγ _
    have hbox := pairBox_sub_of_enl qc 9 hT' h2' hball hx hx' siteOffsets siteOffsets_nonempty
      (by intro o ho ν; simp only [siteOffsets, Finset.mem_singleton] at ho; subst ho; simp)
      (by intro o ho ν; simp only [siteOffsets, Finset.mem_singleton] at ho; subst ho; simp)
    have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    have hdL : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (qc.1 : ℕ) := by exact_mod_cast hd
    have hdn : Blocks.d1 x x' ≤ S.L ^ (n + 1) := hd.trans (Nat.pow_le_pow_right S.Lpos (by omega))
    exact holder_unit_change hd0 hdL (pow_le_pow_right₀ hL1 (by omega)) hβ0 hββ hspj.le hspjn (norm_nonneg _)
      (hψh x x' γ hbox hne hdn hγ)
  -- `p`
  have hp1 : sp S.L S.k (qc.1 : ℕ) ^ 3 * supIn Φ.p (bondIn (enl qc 9)) ≤ gp :=
    supIn_scaled_le _ _ (by positivity) hgp fun μ x hx => hp μ x hx.1 hx.2
  -- the sum
  have hLεn : 12 * ((S.L : ℝ) ^ (qc.1 : ℕ) * ε) * g ≤ 12 * ((S.L : ℝ) ^ n * ε) * g := by gcongr
  show sp S.L S.k (qc.1 : ℕ) ^ 2 * (supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl qc 9)) +
      holdIn (qc.1 : ℕ) Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl qc 9)) (enl qc 9)) +
    sp S.L S.k (qc.1 : ℕ) ^ 2 * (supIn (fun _ : Unit => Φ.ψ) (siteIn (enl qc 9)) +
      holdIn (qc.1 : ℕ) Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl qc 9)) (enl qc 9)) +
    sp S.L S.k (qc.1 : ℕ) ^ 3 * supIn Φ.p (bondIn (enl qc 9)) ≤ _
  rw [mul_add, mul_add]
  linarith

end WalkFamilies
end CoreLean

end
