/-
`prop:sf-vector` of BALABAN_CORE.tex, step (2) of the proof: the hypothesis of `lem:sf-local` on the constraint term
`𝒩u = -πQ_𝖺u` at the concrete constraint operator `Q_𝖺 = a₀²𝖺^{-1}Q(𝐔)^*𝖺Q(𝐔)`, `𝐔 = e^{iX}`, on the fine lattice.

* geometry: `dinf_Xc_pair` (the box `B^{j}(c)` has the `ℓ^∞`-diameter at most `2a_j`), `sc_q_le` (a bond `c` of a
  layer whose box meets `Q₈` about a site `x` has `j(c) ≤ j(x) + 1`, by `lem:layer-bonds`(i)), `sum_le_box_near`
  (the sites within `2La_{j(x)}` of a site of `Q₈` are those of `Q_{8+2L}`);
* `Qat_le`: `|Q(𝐔)B(c)| ≤ (2 + ε̄)a_c^{-4}Σ_{b ∈ B_c}|B(b)|` (`lem:average-kernels` at `𝐔` and at `id`);
* `hs_constraint_le`: `|(Q_𝖺u)(b)| ≤ √N(2 + ε̄)²Σ_{c ∋ b}a_c^{-6}Σ_{b' ∈ B_c}|u(b')|` (the pairing
  `pair1V_constraintOp_QBUc` against the form of a single bond);
* `hQloc_concrete`: the hypothesis `hQloc` of `VecHyp`, with `C_𝒩 = 864√8NL⁸`.
-/
module

public import CoreLean.SFVectorBounds
public import CoreLean.SFConstraintBound

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-! ### The geometry of the boxes of the layer bonds -/

lemma dinf_le_half_j {j : ℕ} {c s : Site NF} (h : s ∈ Blk S.toDomSeq j c) : dinf s c ≤ half S.L j :=
  Finset.sup_le fun ν _ => by
    have hc := SmallFieldBlocks.cd_le_of_mem (S := S.toDomSeq) h ν
    change cd (s ν - c ν) ≤ half S.L j at hc
    exact hc

lemma dinf_self'' (c : Site NF) : dinf c c = 0 := by
  unfold dinf; simp [cd_zero]

lemma dinf_ynext_le (j : ℕ) (y : Site NF) (μ : Fin 4) : dinf (ynext S j y μ) y ≤ S.L ^ j := by
  refine Finset.sup_le fun ν _ => ?_
  simp only [ynext, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, CoreLean.unit, Pi.single_apply, smul_eq_mul]
  split_ifs
  · simpa using cd_intCast_le (N := NF) ((S.L ^ j : ℕ) : ℤ)
  · simp [cd_zero]

/-- The box `B^j(c)` has the `ℓ^∞`-diameter at most `2a_j`. -/
lemma dinf_Xc_pair {j : ℕ} {y s s' : Site NF} {μ : Fin 4} (hs : s ∈ Xc S j y μ) (hs' : s' ∈ Xc S j y μ) :
    dinf s s' ≤ 2 * S.L ^ j := by
  have hh := two_half_add_one S.L_odd j
  have hy := dinf_ynext_le S j y μ
  have hc : ∀ t ∈ Xc S j y μ, ∃ c, (c = y ∨ c = ynext S j y μ) ∧ dinf t c ≤ half S.L j := by
    intro t ht
    unfold Xc at ht
    rcases mem_union.1 ht with h | h
    · exact ⟨y, Or.inl rfl, dinf_le_half_j S h⟩
    · exact ⟨_, Or.inr rfl, dinf_le_half_j S h⟩
  obtain ⟨c, hc1, hc2⟩ := hc s hs
  obtain ⟨c', hc1', hc2'⟩ := hc s' hs'
  have hcc : dinf c c' ≤ S.L ^ j := by
    rcases hc1 with rfl | rfl <;> rcases hc1' with rfl | rfl
    · rw [dinf_self'']; omega
    · rw [dinf_comm]; exact hy
    · exact hy
    · rw [dinf_self'']; omega
  have t1 := dinf_triangle s c s'
  have t2 := dinf_triangle c c' s'
  rw [dinf_comm c' s'] at t2
  omega

/-- **The scale of a layer bond whose box meets `Q₈` about `x`** is at most `j(x) + 1` (`lem:layer-bonds`(i)). -/
lemma sc_q_le (hRM : 11 * (S.L : ℝ) ≤ RMS) {x : Site NF} {z : Fin 4 → ℤ}
    (hz : InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 z) {q : ℕ × Site NF × Fin 4} (hq : q ∈ QB S)
    (hzq : castS (n := NF) z ∈ Xc S q.1 q.2.1 q.2.2) : q.1 ≤ jj x + 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, y, μ⟩ := q
  simp only at hlt hzq
  have hq' := (PartitionUnity.mem_QB_iff (T := S) _).1 hq
  obtain ⟨hjk, hlat, hlb⟩ := hq'
  simp only at hjk hlat hlb
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : (0 : ℝ) < (S.L : ℝ) ^ jj x := by positivity
  have hd1 : (dinf (castS (n := NF) z) x : ℝ) ≤ 8 * (S.L : ℝ) ^ jj x := dinf_castS_le hp x hz
  have hpow : (S.L : ℝ) ^ jj x ≤ (S.L : ℝ) ^ j := pow_le_pow_right₀ hL1 (by omega)
  -- an end of the bond in `Ω_j`
  have hend : ∃ e, S.ef e ∈ S.Ω j ∧ dinf (castS (n := NF) z) e ≤ 2 * S.L ^ j := by
    have hX := dinf_Xc S hzq
    rcases hlb.2.1 with h | h
    · exact ⟨y, h, hX.1⟩
    · refine ⟨ynext S j y μ, ?_, hX.2⟩
      rw [ef_ynext]
      have e : S.ef y + S.shj j μ = S.bend j (S.ef y) μ := rfl
      rw [e]; exact h
  obtain ⟨e, he, hde⟩ := hend
  have hde' : (dinf (castS (n := NF) z) e : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by exact_mod_cast hde
  have hxe : (dinf x e : ℝ) < 11 * (S.L : ℝ) ^ j := by
    have t := dinf_triangle x (castS (n := NF) z) e
    have t' : (dinf x e : ℝ) ≤ dinf x (castS (n := NF) z) + dinf (castS (n := NF) z) e := by exact_mod_cast t
    rw [dinf_comm x (castS (n := NF) z)] at t'
    have : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
    linarith
  have hmem : S.ef x ∈ S.Ω (j - 1) := by
    refine S.layer_bonds_i (c := 11) hRM (by omega) he ?_
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have hη := eta_pos (k := S.k) S.Lpos
    unfold sp
    calc (dinf x e : ℝ) * eta S.L S.k < 11 * (S.L : ℝ) ^ j * eta S.L S.k := mul_lt_mul_of_pos_right hxe hη
      _ = _ := by ring
  have := ((S.toDomSeq).mem_iff x (j - 1)).1 (S.mem_toDomSeq_Ω.2 hmem)
  omega

/-- **The sites near a site of `Q₈` lie in `Q_{8+2L}`**: for a set `T'` of sites within the `ℓ^∞`-distance
`2La_{j(x)}` of `castS n`, `n ∈ Q₈`, the sum of a nonnegative function over `T'` is at most its sum over `Q_{8+2L}`. -/
lemma sum_le_box_near (f : Site NF → ℝ) (hf : ∀ s, 0 ≤ f s) {x : Site NF} {n : Fin 4 → ℤ}
    (hn : InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 n) (T' : Finset (Site NF))
    (hT' : ∀ s ∈ T', (dinf s (castS (n := NF) n) : ℝ) ≤ 2 * S.L * (S.L : ℝ) ^ jj x) :
    ∑ s ∈ T', f s ≤ ∑ w ∈ QF ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) (8 + 2 * S.L), f (castS w) := by
  classical
  set c : ℝ := (S.L : ℝ) ^ jj x
  have hc : 0 < c := pow_pos (by exact_mod_cast S.Lpos) _
  set φ : Site NF → (Fin 4 → ℤ) := fun x' => n + fun ν => (x' ν - castS (n := NF) n ν).valMinAbs
  have hcast : ∀ x', castS (n := NF) (φ x') = x' := fun x' => by
    funext ν
    simp only [φ, castS, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs]
    ring
  have hφ : ∀ x' ∈ T', φ x' ∈ QF c⁻¹ (xbar x) (8 + 2 * S.L) := by
    intro x' hx'
    rw [mem_QF (inv_pos.2 hc)]
    intro ν
    have hcd : (cd (x' ν - castS (n := NF) n ν) : ℝ) ≤ 2 * S.L * c :=
      (by exact_mod_cast cd_le_dinf x' (castS n) ν : (cd (x' ν - castS (n := NF) n ν) : ℝ) ≤ dinf x' (castS n)).trans
        (hT' x' hx')
    have hdl : |((x' ν - castS (n := NF) n ν).valMinAbs : ℝ)| ≤ 2 * S.L * c := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact hcd
    have hnν := hn ν
    unfold tc at hnν ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hc)] at hnν ⊢
    have e : (((φ x' ν - xbar x ν : ℤ)) : ℝ) = ((n ν - xbar x ν : ℤ) : ℝ) +
        ((x' ν - castS (n := NF) n ν).valMinAbs : ℝ) := by
      simp only [φ, Pi.add_apply]; push_cast; ring
    rw [e]
    calc c⁻¹ * |((n ν - xbar x ν : ℤ) : ℝ) + ((x' ν - castS (n := NF) n ν).valMinAbs : ℝ)|
        ≤ c⁻¹ * |((n ν - xbar x ν : ℤ) : ℝ)| + c⁻¹ * (2 * S.L * c) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
      _ ≤ 8 + 2 * S.L := by
          have : c⁻¹ * (2 * S.L * c) = 2 * S.L := by field_simp
          linarith
  have hinj : Set.InjOn φ T' := fun a _ b _ h => by rw [← hcast a, ← hcast b, h]
  calc ∑ x' ∈ T', f x' = ∑ x' ∈ T', f (castS (φ x')) := sum_congr rfl fun x' _ => by rw [hcast]
    _ = ∑ w ∈ T'.image φ, f (castS w) := (sum_image (f := fun w => f (castS w)) hinj).symm
    _ ≤ ∑ w ∈ QF c⁻¹ (xbar x) (8 + 2 * S.L), f (castS w) :=
        sum_le_sum_of_subset_of_nonneg (fun w hw => by
          obtain ⟨x', hx', rfl⟩ := mem_image.1 hw; exact hφ x' hx') fun _ _ _ => hf _

/-! ### The pointwise bound of the constraint term -/

lemma emb_zero' : emb (N := N) (0 : Mat) = 0 := embL.map_zero

lemma pair1V_single1 (μ : Fin 4) (s : Site NF) (Z : Mat) (F : Fin 4 → Site NF → Mat) :
    pair1V S (single1 μ s Z) F = inner ℂ (emb (N := N) Z) (emb (N := N) (F μ s)) := by
  unfold pair1V
  rw [Finset.sum_eq_single μ, Finset.sum_eq_single s]
  · simp [single1]
  · intro x _ hx; simp [single1, Pi.single_eq_of_ne hx, emb_zero']
  · intro h; exact absurd (Finset.mem_univ s) h
  · intro ν _ hν
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [single1, Pi.single_eq_of_ne hν, emb_zero']
  · intro h; exact absurd (Finset.mem_univ μ) h

lemma Bstar_single1 (μ : Fin 4) (s : Site NF) (Z : Mat) : Bstar S (single1 μ s Z) = single1 μ s Zᴴ := by
  funext ν x
  simp only [Bstar, single1]
  by_cases hν : ν = μ
  · subst hν; by_cases hx : x = s
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx]
  · simp [Pi.single_eq_of_ne hν]

lemma sum_Bq_single1 (q : ℕ × Site NF × Fin 4) (μ : Fin 4) (s : Site NF) (Y : Mat) :
    ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖single1 μ s Y b.2 b.1‖ ≤ ‖Y‖ ∧
      ((s, μ) ∉ Bq S q.1 q.2.1 q.2.2 → ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖single1 μ s Y b.2 b.1‖ = 0) := by
  have hb : ∀ b : Site NF × Fin 4, b ≠ (s, μ) → ‖single1 μ s Y b.2 b.1‖ = 0 := by
    intro b hb
    obtain ⟨x, ν⟩ := b
    simp only [single1]
    by_cases hν : ν = μ
    · subst hν
      have hx : x ≠ s := fun h => hb (by rw [h])
      simp [Pi.single_eq_of_ne hx]
    · simp [Pi.single_eq_of_ne hν]
  constructor
  · by_cases hmem : (s, μ) ∈ Bq S q.1 q.2.1 q.2.2
    · rw [Finset.sum_eq_single_of_mem _ hmem fun b _ h => hb b h]
      simp [single1]
    · rw [Finset.sum_eq_zero fun b hb' => hb b fun h => hmem (h ▸ hb')]; exact norm_nonneg _
  · intro hmem
    exact Finset.sum_eq_zero fun b hb' => hb b fun h => hmem (h ▸ hb')

/-- **The kernel of `Q(𝐔)`** at a bond of the layers: `|Q(e^{iX})B(c)| ≤ (2 + ε̄)a_c^{-4}Σ_{b ∈ B_c}|B(b)|`. -/
theorem Qat_le (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c Ko C : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
        (hαc : α₁ * S.L ≤ c) (hKαc : Ko * (α₁ * S.L) ≤ c) (B : Fin 4 → Site NF → Mat)
        {q : ℕ × Site NF × Fin 4} (hq : q ∈ QB S),
      ‖Qat S (cfgX X) B q‖ ≤ (2 + (Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1)) *
        (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ := by
  obtain ⟨c, Ko, C, hc, hKo, hC, hd⟩ := Qat_diff_le h₀ hh₀ G hGc hN
  refine ⟨c, Ko, C, hc, hKo, hC, fun S hSL hRM hn X α₁ hX hα0 hαc hKαc B q hq => ?_⟩
  subst hSL
  obtain ⟨j, y, μ⟩ := q
  have h1 := hd S rfl hRM hn hq hX hα0 hαc hKαc B
  have h2 := Qat_one_le S B hq hn
  have h3 := norm_add_le (Qat S (cfgX X) B (j, y, μ) - Qat S RelativeAverage.oneC B (j, y, μ))
    (Qat S RelativeAverage.oneC B (j, y, μ))
  rw [sub_add_cancel] at h3
  simp only
  linarith

/-- **The pointwise bound of the constraint term**: for `Q_𝖺 = a₀²𝖺^{-1}Q(𝐔)^*𝖺Q(𝐔)` and a fine bond `(s, μ)`,
`|(Q_𝖺u)_μ(s)| ≤ √NK²Σ_{c ∋ (s, μ)}a_c^{-6}Σ_{b ∈ B_c}|u(b)|` whenever `|Q(𝐔)B(c)| ≤ Ka_c^{-4}Σ_{b ∈ B_c}|B(b)|`. -/
theorem hs_constraint_le [NeZero N] (U : Config N NF) {aa : ℂ} (haa : aa ≠ 0) {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hk : ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S U B q‖ ≤ KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖)
    (u : Fin 4 → Site NF → Mat) (μ : Fin 4) (s : Site NF) :
    hs ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U aa u) μ s) ≤
      Real.sqrt N * KQ ^ 2 * ∑ q ∈ (QB S).filter (fun q => (s, μ) ∈ Bq S q.1 q.2.1 q.2.2),
        (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set W := (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U aa u)
  set Z := W μ s
  -- the pairing with the form of a single bond
  have ha0 : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hpair : ∀ B, pair1V S B W = QBUc S U B u := fun B => by
    rw [pair1V_smul_right, pair1V_constraintOp_QBUc]
    have h2 : ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    rw [show ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 * aa⁻¹ * (aa * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ *
      QBUc S U B u) = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹) *
        (aa⁻¹ * aa) * QBUc S U B u by ring, mul_inv_cancel₀ h2, inv_mul_cancel₀ haa, one_mul, one_mul]
  have hZ : ((‖emb (N := N) Z‖ ^ 2 : ℝ) : ℂ) = QBUc S U (single1 μ s Z) u := by
    rw [← hpair, pair1V_single1, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    norm_cast
  -- the terms of `QBUc`
  set R := ∑ q ∈ (QB S).filter (fun q => (s, μ) ∈ Bq S q.1 q.2.1 q.2.2),
    (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ with hR
  have hR0 : 0 ≤ R := sum_nonneg fun q _ => by positivity
  have hterm : ∀ q ∈ QB S, ‖(((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) *
      inner ℂ (emb (N := N) (Qat S U (Bstar S (single1 μ s Z)) q)ᴴ) (emb (N := N) (Qat S U u q))‖ ≤
      (if (s, μ) ∈ Bq S q.1 q.2.1 q.2.2 then
        N * KQ ^ 2 * ‖Z‖ * ((((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖) else 0) := by
    intro q hq
    rw [Bstar_single1]
    have hk1 := hk (single1 μ s Zᴴ) q hq
    have hk2 := hk u q hq
    obtain ⟨hs1, hs0⟩ := sum_Bq_single1 S q μ s Zᴴ
    have hp : (0 : ℝ) < ((S.L : ℝ) ^ q.1) := by positivity
    have hcast : (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℝ) = ((S.L : ℝ) ^ q.1) ^ 2 := by push_cast; ring
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), hcast]
    have hin := norm_inner_le_norm (𝕜 := ℂ) (emb (N := N) (Qat S U (single1 μ s Zᴴ) q)ᴴ) (emb (N := N) (Qat S U u q))
    rw [norm_emb, norm_emb, hs_conjTranspose] at hin
    have hop1 := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) (Qat S U (single1 μ s Zᴴ) q)
    have hop2 := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) (Qat S U u q)
    have hZH : ‖Zᴴ‖ = ‖Z‖ := Matrix.l2_opNorm_conjTranspose Z
    split_ifs with hmem
    · have hb1 : ‖Qat S U (single1 μ s Zᴴ) q‖ ≤ KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Z‖ := by
        refine hk1.trans ?_; rw [← hZH]; gcongr
      have hS0 : 0 ≤ ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ := sum_nonneg fun _ _ => norm_nonneg _
      have hQ1 : 0 ≤ ‖Qat S U (single1 μ s Zᴴ) q‖ := norm_nonneg _
      have hQ2 : 0 ≤ ‖Qat S U u q‖ := norm_nonneg _
      calc ((S.L : ℝ) ^ q.1) ^ 2 * ‖inner ℂ (emb (N := N) (Qat S U (single1 μ s Zᴴ) q)ᴴ) (emb (N := N) (Qat S U u q))‖
          ≤ ((S.L : ℝ) ^ q.1) ^ 2 * (Real.sqrt N * ‖Qat S U (single1 μ s Zᴴ) q‖ *
              (Real.sqrt N * ‖Qat S U u q‖)) := by
            refine mul_le_mul_of_nonneg_left (hin.trans ?_) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hop1 hsN.le) (mul_le_mul_of_nonneg_left hop2 hsN.le)
              (mul_nonneg hsN.le (hs_nonneg _)) (mul_nonneg hsN.le hQ1)
        _ ≤ ((S.L : ℝ) ^ q.1) ^ 2 * (Real.sqrt N * (KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Z‖) *
              (Real.sqrt N * (KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 hsN.le) (mul_le_mul_of_nonneg_left hk2 hsN.le)
              (mul_nonneg hsN.le hQ2) (by positivity)
        _ = N * KQ ^ 2 * ‖Z‖ * ((((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖) := by
            have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
            have key : ∀ (a r K Zn Sm : ℝ), 0 < a → a ^ 2 * (r * (K * (a ^ 4)⁻¹ * Zn) * (r * (K * (a ^ 4)⁻¹ * Sm))) =
                (r * r) * K ^ 2 * Zn * ((a ^ 6)⁻¹ * Sm) := by
              intro a r K Zn Sm ha; field_simp
            rw [key _ _ _ _ _ hp, hsq]
    · have hq0 : Qat S U (single1 μ s Zᴴ) q = 0 := by
        have := hk1; rw [hs0 hmem, mul_zero] at this
        exact norm_le_zero_iff.1 this
      rw [hq0, Matrix.conjTranspose_zero, emb_zero', inner_zero_left, norm_zero, mul_zero]
  -- the bound of `|emb Z|²`
  have hmain : ‖emb (N := N) Z‖ ^ 2 ≤ N * KQ ^ 2 * ‖Z‖ * R := by
    have h1 : ‖emb (N := N) Z‖ ^ 2 ≤ ‖QBUc S U (single1 μ s Z) u‖ := by
      rw [← hZ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine h1.trans ?_
    unfold QBUc
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun q hq => hterm q hq).trans ?_
    rw [← Finset.sum_filter, hR, Finset.mul_sum]
  -- dividing by `|Z|`
  rw [norm_emb] at hmain
  have hop := opNorm_le_sqrt_mul_hs Z
  have hZ0 := hs_nonneg Z
  by_cases hz : hs Z = 0
  · rw [hz]; positivity
  · have hzp : 0 < hs Z := lt_of_le_of_ne hZ0 (Ne.symm hz)
    have h2 : N * hs Z ^ 2 ≤ N * (KQ ^ 2 * Real.sqrt N * R) * hs Z := by
      have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
      calc N * hs Z ^ 2 = (Real.sqrt N * hs Z) ^ 2 := by rw [mul_pow, hsq]
        _ ≤ N * KQ ^ 2 * ‖Z‖ * R := hmain
        _ ≤ N * KQ ^ 2 * (Real.sqrt N * hs Z) * R := by gcongr
        _ = N * (KQ ^ 2 * Real.sqrt N * R) * hs Z := by ring
    have h3 : hs Z ≤ KQ ^ 2 * Real.sqrt N * R := by
      have : N * hs Z * hs Z ≤ N * (KQ ^ 2 * Real.sqrt N * R) * hs Z := by nlinarith
      have := le_of_mul_le_mul_right this hzp
      exact le_of_mul_le_mul_left this hN0
    calc hs Z ≤ KQ ^ 2 * Real.sqrt N * R := h3
      _ = _ := by rw [hR]; ring

/-! ### The local `L²` bound of the constraint term -/

lemma sum_le_sqrt_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ≤ √(s.card * ∑ i ∈ s, f i ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  exact Real.le_sqrt_of_sq_le h

/-- **The hypothesis `hQloc` of `VecHyp` at the concrete constraint operator** (step (2) of `prop:sf-vector`): on
the box `Q₈` about a site `x`, `a_{j(x)}²|πQ_𝖺u| ≤ 864√8NL⁸‖u‖_{L²(Q_{8+2L})}` in the normalised `L²`-norm `pn` of
`lem:sf-local`. -/
theorem hQloc_concrete (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c Ko C : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS) (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS)
        (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
        (hαc : α₁ * S.L ≤ c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hε : Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1 ≤ 1)
        (hG : G.LieInput) {aa : ℂ} (haa : aa ≠ 0) (u : Fin 4 → Site NF → Mat) (x : Site NF)
        (z : Fin 4 → ℤ) (hz : InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 z),
      ‖SFBox.liftM (N := N) (fun k x' => (((S.L : ℝ) ^ jj x) ^ 2 : ℝ) •
          (-piProj hG ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
            SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
              (cfgX X) aa) u k x'))) z‖ ≤
        864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8 * pn ((S.L : ℝ) ^ jj x)⁻¹
          (QF ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) (8 + 2 * S.L)) 2 (fun z => ‖SFBox.liftM (N := N) u z‖) := by
  classical
  obtain ⟨c, Ko, C, hc, hKo, hC, hQ⟩ := Qat_le h₀ hh₀ G hGc hN
  refine ⟨c, Ko, C, hc, hKo, hC, fun S hSL hRM hRM11 hRM8 hRMn hn X α₁ hX hα0 hαc hKαc hε hG aa haa u x z hz => ?_⟩
  subst hSL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  set ε := Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1
  set KQ := 2 + ε
  have hε0 : -1 < ε := by have := Real.exp_pos (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))); simp only [ε]; linarith
  have hKQ0 : 0 ≤ KQ := by simp only [KQ]; linarith
  have hKQ3 : KQ ≤ 3 := by simp only [KQ]; linarith
  have hk : ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S (cfgX X) B q‖ ≤ KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ :=
    fun B q hq => hQ S rfl hRM hn hX hα0 hαc hKαc B hq
  set j := jj x
  set s : Site NF := castS z
  set T := QF ((S.L : ℝ) ^ j)⁻¹ (xbar x) (8 + 2 * S.L)
  set Su := ∑ w ∈ T, nsq (fun k => u k (castS w)) with hSu
  have hS0 : 0 ≤ Su := sum_nonneg fun _ _ => nsq_nonneg _
  have hj1 : j ≤ jj s + 1 := by
    have h := box_mem_Ω S hRM8 x (show (8 : ℝ) ≤ 9 + 2 * S.L by linarith) hz
    have := ((S.toDomSeq).mem_iff s _).1 (S.mem_toDomSeq_Ω.2 h)
    omega
  have hpj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  -- one box
  have hq_term : ∀ k, ∀ q ∈ (QB S).filter (fun q => (s, k) ∈ Bq S q.1 q.2.1 q.2.2),
      (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ≤
        Real.sqrt 8 * Real.sqrt N * (S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹ * √Su := by
    intro k q hqf
    obtain ⟨hq, hb⟩ := Finset.mem_filter.1 hqf
    have hq' := (PartitionUnity.mem_QB_iff (T := S) _).1 hq
    obtain ⟨hjk, hlat, -⟩ := hq'
    have hsX : s ∈ Xc S q.1 q.2.1 q.2.2 := by
      simp only [Bq, mem_filter, mem_product, mem_univ, true_and] at hb; exact hb.1
    have hlo : jj s ≤ q.1 + 1 := (card_QB_bond S hRMn (s, k)).2 q hq hb
    have hhi : q.1 ≤ j + 1 := sc_q_le S hRM11 hz hq hsX
    have hpq : (0 : ℝ) < (S.L : ℝ) ^ q.1 := by positivity
    -- Cauchy–Schwarz over the box
    have hcard : ((Bq S q.1 q.2.1 q.2.2).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ q.1) ^ 4 := by
      have := card_Bq S (by omega) hlat q.2.2
      exact_mod_cast this
    have hsq : ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ^ 2 ≤ N * Su := by
      have h1 : ∀ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ^ 2 ≤ N * hs2 (u b.2 b.1) := fun b _ => by
        have := opNorm_le_sqrt_mul_hs (u b.2 b.1)
        have h2 : ‖u b.2 b.1‖ ^ 2 ≤ (Real.sqrt N * hs (u b.2 b.1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
        rwa [mul_pow, Real.sq_sqrt hN0.le, hs_sq] at h2
      have hsub : Bq S q.1 q.2.1 q.2.2 ⊆ Xc S q.1 q.2.1 q.2.2 ×ˢ univ := fun b hb' => by
        simp only [Bq, mem_filter, mem_product, mem_univ, true_and] at hb'
        exact mem_product.2 ⟨hb'.1, mem_univ _⟩
      calc ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ^ 2
          ≤ ∑ b ∈ Bq S q.1 q.2.1 q.2.2, N * hs2 (u b.2 b.1) := sum_le_sum h1
        _ ≤ ∑ b ∈ Xc S q.1 q.2.1 q.2.2 ×ˢ (univ : Finset (Fin 4)), N * hs2 (u b.2 b.1) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg hN0.le (hs2_nonneg _)
        _ = N * ∑ s' ∈ Xc S q.1 q.2.1 q.2.2, nsq (fun k => u k s') := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine sum_congr rfl fun s' _ => ?_
            rw [nsq, Finset.mul_sum]
        _ ≤ N * Su := by
            refine mul_le_mul_of_nonneg_left ?_ hN0.le
            refine sum_le_box_near S (fun s' => nsq (fun k => u k s')) (fun _ => nsq_nonneg _) hz _ fun s' hs' => ?_
            have hd := dinf_Xc_pair S hs' hsX
            have hpow : (S.L : ℝ) ^ q.1 ≤ S.L * (S.L : ℝ) ^ j := by
              rw [← pow_succ']; exact pow_le_pow_right₀ hL1 hhi
            have : (dinf s' s : ℝ) ≤ 2 * (S.L : ℝ) ^ q.1 := by exact_mod_cast hd
            linarith
    have hCS := sum_le_sqrt_card_mul (Bq S q.1 q.2.1 q.2.2) (fun b => ‖u b.2 b.1‖)
    have hb1 : ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ≤
        Real.sqrt 8 * Real.sqrt N * ((S.L : ℝ) ^ q.1) ^ 2 * √Su := by
      refine hCS.trans ?_
      have h2 : ((Bq S q.1 q.2.1 q.2.2).card : ℝ) * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ^ 2 ≤
          8 * ((S.L : ℝ) ^ q.1) ^ 4 * (N * Su) :=
        mul_le_mul hcard hsq (sum_nonneg fun _ _ => by positivity) (by positivity)
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      rw [show 8 * ((S.L : ℝ) ^ q.1) ^ 4 * (N * Su) = (((S.L : ℝ) ^ q.1) ^ 2) ^ 2 * (8 * N * Su) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
      ring
    have hscale : ((S.L : ℝ) ^ q.1)⁻¹ ^ 4 ≤ (S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹ := by
      rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        ← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖
        ≤ (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * (Real.sqrt 8 * Real.sqrt N * ((S.L : ℝ) ^ q.1) ^ 2 * √Su) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = Real.sqrt 8 * Real.sqrt N * ((S.L : ℝ) ^ q.1)⁻¹ ^ 4 * √Su := by field_simp
      _ ≤ Real.sqrt 8 * Real.sqrt N * ((S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹) * √Su := by gcongr
      _ = _ := by ring
  -- the value at a bond
  have hW : ∀ k, hs ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) aa) u k s) ≤
      Real.sqrt N * KQ ^ 2 * (24 * (Real.sqrt 8 * Real.sqrt N * (S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹ * √Su)) := by
    intro k
    refine (hs_constraint_le S (cfgX X) haa hKQ0 hk u k s).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum (hq_term k)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hc24 := (card_QB_bond S hRMn (s, k)).1
    have : ((QB S).filter (fun q => (s, k) ∈ Bq S q.1 q.2.1 q.2.2)).card ≤ 24 := by convert hc24
    exact_mod_cast this
  -- the lifted value
  rw [pn_liftM, norm_liftM]
  refine (mul_le_mul_of_nonneg_left (sqrt_nsq_le_sum _) hsN.le).trans ?_
  have hk2 : ∀ k, hs ((((S.L : ℝ) ^ j) ^ 2 : ℝ) • -piProj hG ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) aa) u k s)) ≤ ((S.L : ℝ) ^ j) ^ 2 *
      (Real.sqrt N * KQ ^ 2 * (24 * (Real.sqrt 8 * Real.sqrt N * (S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹ * √Su))) := by
    intro k
    rw [← Complex.coe_smul, RegularAverages.hs_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), SupportCont.hs_neg]
    exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans (hW k)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk2 k) hsN.le).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKQ2 : KQ ^ 2 ≤ 9 := by nlinarith
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have e1 : ((S.L : ℝ) ^ j) ^ 2 * ((S.L : ℝ) ^ (4 * j))⁻¹ = (((S.L : ℝ) ^ j)⁻¹) ^ 2 := by
    rw [pow_mul', ← inv_pow]; field_simp
  calc Real.sqrt N * ((4 : ℕ) * (((S.L : ℝ) ^ j) ^ 2 *
        (Real.sqrt N * KQ ^ 2 * (24 * (Real.sqrt 8 * Real.sqrt N * (S.L : ℝ) ^ 8 * ((S.L : ℝ) ^ (4 * j))⁻¹ * √Su)))))
      = 96 * Real.sqrt 8 * (Real.sqrt N * Real.sqrt N) * KQ ^ 2 * (S.L : ℝ) ^ 8 *
          (Real.sqrt N * ((((S.L : ℝ) ^ j) ^ 2 * ((S.L : ℝ) ^ (4 * j))⁻¹) * √Su)) := by push_cast; ring
    _ = 96 * Real.sqrt 8 * N * KQ ^ 2 * (S.L : ℝ) ^ 8 * (Real.sqrt N * (((S.L : ℝ) ^ j)⁻¹) ^ 2 * √Su) := by
        rw [hsq, e1]; ring
    _ ≤ 96 * Real.sqrt 8 * N * 9 * (S.L : ℝ) ^ 8 * (Real.sqrt N * (((S.L : ℝ) ^ j)⁻¹) ^ 2 * √Su) := by gcongr
    _ = _ := by ring

end SFBounds
end CoreLean

end
