module

public import CoreLean.WilsonLoop.Core.BoundaryMoveFn

/-!
# The size of the form of a move on the blocks of a boundary term

`prop:boundary-potentials`(i) (Core, `BALABAN_CORE.tex`): for a form `𝐇` with numbers at most `t` at the scale `n` on the domain of a
term, and at most `tE` on its inner set, the size in the unit of a block of the order `i ≤ n` is at most `tL^{-(n-i)}`, so that the
move is small (`smallMove_cutForm`), `u_𝐇⁻¹r` is a rotation for the term, and `𝒯_𝐇h` is a boundary field for it
(`rotation_field_of_fieldBounds`), under the conditions `16C t_* ≤ θ_i (L/2)^{n-i}` and `8C t_*E ≤ 3·2^{-1}𝔡_i (L/2)^{n-i}`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

section Size

variable [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ}

/-- The order of a site for the old sequence is at most `n`. -/
theorem sc_oldSeq_le (x : Fine[oldSeq S n]) : (oldSeq S n).toDomSeq.sc x ≤ n := by
  by_contra h
  have h1 : (oldSeq S n).ef x ∈ (oldSeq S n).Ω ((oldSeq S n).toDomSeq.sc x) := (oldSeq S n).toDomSeq.mem_sc x
  have h2 : (oldSeq S n).Ω ((oldSeq S n).toDomSeq.sc x) = ∅ := ite_eq_right h
  rw [h2] at h1
  exact h1

/-- The numbers of a form at the bonds of `W`, in the unit of a scale `i ≤ n`. -/
theorem sp_mul_cutForm_le {Z : Set (Tor (ellT S.L S.mT))} {W : Set (Fin 4 × Fine[S])} {V : Cfg[S]} {β t : ℝ} {H : Forms[S]}
    (hH : FieldBounds S Z n V β t H) (ht : 0 ≤ t) {i : ℕ} (hi : i ≤ n) {ρ : Fin 4} {x : Fine[S]}
    (hW : (ρ, x) ∈ W → x ∈ fineSet S Z ∧ x + unit _ ρ ∈ fineSet S Z) :
    sp S.L S.k i * ‖cutForm W H ρ x‖ ≤ t / (S.L : ℝ) ^ (n - i) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  unfold cutForm
  split_ifs with hm
  · have h1 : ‖H ρ x‖ ≤ sup1On S Z H := norm_le_sup1On S H (hW hm)
    have h2 : sp S.L S.k n * ‖H ρ x‖ ≤ t :=
      (mul_le_mul_of_nonneg_left h1 (Lattices.sp_pos S.Lpos n).le).trans hH.sup
    have e : sp S.L S.k n = sp S.L S.k i * (S.L : ℝ) ^ (n - i) := by
      simp only [sp]
      rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hi]
    rw [le_div_iff₀ (by positivity)]
    calc _ = sp S.L S.k n * ‖H ρ x‖ := by rw [e]; ring
      _ ≤ t := h2
  · rw [norm_zero, mul_zero]; positivity

/-- **The move is small** (`prop:boundary-potentials`(i)). -/
theorem smallMove_cutForm {c α : ℝ} {U₀ : Cfg[oldSeq S n]} {A : Forms[oldSeq S n]} {𝔅 : Set (BPt (oldSeq S n))} (hbase : SmallMove G (oldSeq S n) c U₀ A 0 α 𝔅)
    {Z : Set (Tor (ellT S.L S.mT))} {W : Set (Fin 4 × Fine[S])}
    (hW : ∀ b ∈ W, b.2 ∈ fineSet S Z ∧ b.2 + unit _ b.1 ∈ fineSet S Z) {V : Cfg[S]} {β t : ℝ} {H : Forms[S]}
    (hHm : ∀ ν x, H ν x ∈ G.lieC) (hH : FieldBounds S Z n V β t H) (htc : t ≤ c) :
    SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 := by
  have ht := hH.nonneg
  refine ⟨hbase.nonneg, hbase.le, hbase.gauge, hbase.chart, fun μ x => ⟨(hbase.mem μ x).1, ?_⟩, fun μ x hx hx' => ⟨(hbase.size μ x hx hx').1, ?_⟩⟩
  · unfold cutForm
    split_ifs
    · exact hHm μ x
    · exact (hbase.mem μ x).2
  · have hi := sc_oldSeq_le (S := S) (n := n) x
    have h1 := sp_mul_cutForm_le (W := W) hH ht hi (ρ := μ) (x := x) fun h => hW _ h
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have e : vectorBlockSpacing (oldSeq S n) x = sp S.L S.k ((oldSeq S n).toDomSeq.sc x) := by
      simp only [vectorBlockSpacing, sp, a0]
      exact mul_comm _ _
    rw [e]
    exact h1.trans ((div_le_self ht (one_le_pow₀ hL1)).trans htc)

/-- The block of a site of the layer `i`. -/
theorem exists_block_of_layer {i : ℕ} (hi : i ≤ n) {x : Fine[oldSeq S n]} (hx : S.ef x ∈ S.Ω i)
    (hx' : i < n → S.ef x ∉ S.Ω (i + 1)) : ∃ p : BPt (oldSeq S n), p.val.1 = i ∧ (oldSeq S n).ef x ∈ (oldSeq S n).Δy p.val := by
  refine ⟨determiningBlockOfFine (oldSeq S n) x, ?_, mem_determiningBlockOfFine (oldSeq S n) x⟩
  obtain ⟨y, -, h1, h2⟩ := determiningBlock_fine_centre (oldSeq S n) (determiningBlockOfFine (oldSeq S n) x)
  have h3 : (oldSeq S n).toDomSeq.sc x = (determiningBlockOfFine (oldSeq S n) x).val.1 := by
    rw [← h1, ← h2 x (mem_determiningBlockOfFine (oldSeq S n) x), SmallFieldBlocks.sc_bc]
  rw [← h3]
  refine le_antisymm ?_ ?_
  · by_contra hc
    have h4 : i + 1 ≤ (oldSeq S n).toDomSeq.sc x := by omega
    have h5 : i < n := by have := sc_oldSeq_le (S := S) (n := n) x; omega
    have h6 : (oldSeq S n).ef x ∈ (oldSeq S n).Ω (i + 1) := ((oldSeq S n).toDomSeq.mem_iff x (i + 1)).2 h4
    have h7 : (oldSeq S n).Ω (i + 1) = S.Ω (i + 1) := ite_eq_left h5
    rw [h7] at h6
    exact hx' h5 h6
  · refine ((oldSeq S n).toDomSeq.mem_iff x i).1 ?_
    show (oldSeq S n).ef x ∈ (oldSeq S n).Ω i
    rw [show (oldSeq S n).Ω i = S.Ω i from ite_eq_left hi]
    exact hx

/-- **`prop:boundary-potentials`(i), the arguments of the term**: for a form with numbers at most `t < t_*` on the domain and at most
`tE` on the inner set, which contains the bonds of `W` in the blocks of the bonds of the boundary field, the function `u_𝐇⁻¹r` is a
rotation for the term and `𝒯_𝐇h` is a boundary field for it, if `r` is for a term at scale `n + 1` with a margin of at most `9/8` and `h` with the margin `1`. -/
theorem rotation_field_of_fieldBounds {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq S n))
    {U₀ : Cfg[oldSeq S n]} {A : Forms[oldSeq S n]} {𝔅 : Set (BPt (oldSeq S n))} (hbase : SmallMove G (oldSeq S n) c U₀ A 0 α 𝔅)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {W : Set (Fin 4 × Fine[S])}
    (hW : ∀ b ∈ W, b.2 ∈ fineSet S Z ∧ b.2 + unit _ b.1 ∈ fineSet S Z) {V : Cfg[S]} {β t ts E : ℝ} (hts : ts ≤ c) (hE : 0 ≤ E)
    (hE1 : E ≤ 1) {H : Forms[S]} (hHm : ∀ ν x, H ν x ∈ G.lieC) (ht : t < ts) (hH : FieldBounds S Z n V β t H)
    (hHs : FieldBounds S Zs n V β (t * E) H) {j : ℕ} (hjn : j ≤ n) {ρ : BoundaryRadii} (hρ : ρ.IsValid j)
    (hd : ∀ i, ρ.field i ≤ 1 / 16) {Ω : ℕ → Finset Fine[oldSeq S n]} (hΩ : ∀ i ≤ n + 1, ∀ x, x ∈ Ω i ↔ S.ef x ∈ S.Ω i)
    {Y : Finset Fine[oldSeq S n]} (hY : ∀ x ∈ Y, x ∈ blockSet (oldSeq S n) 𝔅) {Sb : ℕ → Set (Fin 4 × Fine[oldSeq S n])}
    (hSb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → ∃ p₁ p₂ : BPt (oldSeq S n),
      MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x)) ∧ ∀ ν z, (ν, z) ∈ W →
        z ∈ twoBlocks (oldSeq S n) p₁ p₂ → z + unit _ ν ∈ twoBlocks (oldSeq S n) p₁ p₂ →
          z ∈ fineSet S Zs ∧ z + unit _ ν ∈ fineSet S Zs)
    (hrot : ∀ i, 1 ≤ i → i ≤ j → 16 * (C * (ts / (S.L : ℝ) ^ (n - i))) ≤ ρ.rotation i * 2⁻¹ ^ (n - i))
    (hfield : ∀ i, i + 1 ≤ j → 8 * (C * (ts * E / (S.L : ℝ) ^ (n - (i + 1)))) ≤
      3 * (ρ.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1))))
    {lam : ℝ} (hlam : lam ≤ 9 / 8) {r : Fine[oldSeq S n] → GLN} (hr : IsRotation G Ω ⟨ρ.rotation, lam, ρ.field⟩ (n + 1) Y r) {h : Fin j → Forms[oldSeq S n]}
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → h i μ x ∈ G.lieC ∧
      ‖h i μ x‖ < ρ.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2) :
    SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 ∧
      IsRotation G Ω ρ j Y (moveRotation (oldSeq S n) U₀ A (cutForm W H) Y r) ∧
        IsBoundaryField G ρ j Sb (moveField (oldSeq S n) U₀ A (cutForm W H) Sb h) := by
  have ht0 := hH.nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hC := K.C_pos
  have hs := smallMove_cutForm hbase hW hHm hH (ht.le.trans hts)
  have hmono : ∀ (a b : ℝ) (m : ℕ), a ≤ b → C * (a / (S.L : ℝ) ^ m) ≤ C * (b / (S.L : ℝ) ^ m) := fun a b m hab =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab (by positivity)) hC.le
  refine ⟨hs, isRotation_moveRotation K hS hs hjn hρ hY ?_ (fun x _ hx1 => ?_) hlam hr, isBoundaryField_moveField K hS hs hjn hρ hd ?_ hh⟩
  · intro x hx i hi hij hxi hxi'
    obtain ⟨p, hp, hxp⟩ := exists_block_of_layer (hij.trans hjn) ((hΩ i (by omega) x).1 hxi) fun _ => fun h1 => hxi' ((hΩ _ (by omega) x).2 h1)
    refine ⟨p, t / (S.L : ℝ) ^ (n - i), hp ▸ hi, hxp, by positivity, ?_, ?_, ?_⟩
    · exact (div_le_self ht0 (one_le_pow₀ hL1)).trans (ht.le.trans hts)
    · intro ν z _ _
      rw [hp]
      exact sp_mul_cutForm_le (W := W) hH ht0 (hij.trans hjn) fun h1 => hW _ h1
    · exact (mul_le_mul_of_nonneg_left (hmono t ts (n - i) ht.le) (by norm_num)).trans (hrot i hi hij)
  · obtain ⟨p, hp, hxp⟩ := exists_block_of_layer (S := S) (x := x) (Nat.zero_le n) (by rw [S.Ω_zero]; exact Set.mem_univ _) fun _ => fun h1 => hx1 ((hΩ _ (by omega) x).2 h1)
    exact pairTransformation_scale_zero (oldSeq S n) U₀ A (cutForm W H) p hp x hxp
  · intro i μ x hx
    obtain ⟨p₁, p₂, hB, hin⟩ := hSb i μ x hx
    have htE : 0 ≤ t * E := mul_nonneg ht0 hE
    refine ⟨p₁, p₂, t * E / (S.L : ℝ) ^ (n - (i + 1)), hB, by positivity, ?_, ?_, ?_⟩
    · exact (div_le_self htE (one_le_pow₀ hL1)).trans ((mul_le_of_le_one_right ht0 hE1).trans (ht.le.trans hts))
    · intro ν z h0 h1
      have hi : (i : ℕ) + 1 ≤ n := Nat.succ_le_iff.2 (i.2.trans_le hjn)
      have key : ∀ p : BPt (oldSeq S n), p.val.1 = i + 1 ∨ p.val.1 = i → (oldSeq S n).ef z ∈ (oldSeq S n).Δy p.val →
          vectorBlockSpacing (oldSeq S n) z * ‖cutForm W H ν z‖ ≤ t * E / (S.L : ℝ) ^ (n - (i + 1)) := fun p hp hz => by
        rw [determiningBlock_local_spacing (oldSeq S n) p z hz]
        refine (sp_mul_cutForm_le (W := W) hHs htE (by omega : p.val.1 ≤ n) fun h2 => hin ν z h2 h0 h1).trans ?_
        exact div_le_div_of_nonneg_left htE (by positivity) (pow_le_pow_right₀ hL1 (by omega))
      exact h0.elim (key p₁ hB.order₁) (key p₂ hB.order₂)
    · exact (mul_le_mul_of_nonneg_left (hmono _ _ _ (mul_le_mul_of_nonneg_right ht.le hE)) (by norm_num)).trans
        (hfield i (Nat.succ_le_iff.2 i.2))

end Size

end CoreLean.WilsonLoop

end
