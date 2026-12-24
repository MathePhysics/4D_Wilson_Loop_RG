module

public import CoreLean.ParametrixFinal
public import CoreLean.KindsBlockNorm

@[expose] public section

/-! # `lem:block-walks`(i): the products `Qh²·G·Q^*h̄²`

BALABAN_CORE.tex, l. 10234–10245. `lem:walk-expansion-product`(i) (`prod_family`) for `G·Q^*h̄²` (`p' = 0`, rate
`δ₀/4`) gives a family from data to fields with `(c₁(¼, δ₀/4)N''B'_wC_lf, 1, δ₀/8)`; for `Qh²·(GQ^*h̄²)` (`p' = 1`,
rate `δ₀/8`, `Qh²` taken at the smaller rate, `IsWalkFamily.mono_rate`) it gives a family from data to data with
`(C_Y, 2, δ₀/16)`, `C_Y = c₁(¼, δ₀/8)c₁(¼, δ₀/4)LN''²C_lf²B'_w`. The nested pairs are the linked triples
(`tripleEquiv`: a walk is linked to a composed walk iff it is linked to its first factor, `RWalk.linked_compose_iff`),
and `prod_expansion` twice gives the expansion of `QGQ^*`. The entries of a family of terms on the data are bounded by
(W1) at `y = c₋` with the input `δ_{c'}Z` (`entry_le_of_family`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section General

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}

/-- A family with the constants `(B, p, δ)` is one with any equal constants. -/
lemma IsWalkFamily.congr_params {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hB : B = B') (hp : p = p')
    (hδ : δ = δ') : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ' ω b K := by
  subst hB hp hδ
  exact h

/-- An expansion transported along an equivalence of the index sets. -/
lemma IsWalkExpansion.equiv {I J : Type*} (e : J ≃ I) {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N}
    {Kop : E₁ →L[ℂ] E₂} (h : IsWalkExpansion K Φ Kop) : IsWalkExpansion (fun x => K (e x)) Φ Kop :=
  fun f => (e.hasSum_iff (f := fun ι => K ι Φ f)).mpr (h f)

/-- A walk is linked to a composed walk iff it is linked to its first factor. -/
lemma RWalk.linked_compose_iff {ω ω₁ ω₂ : RWalk hD RW} (h : ω₁.Linked ω₂) :
    ω.Linked (RWalk.compose h) ↔ ω.Linked ω₁ := by
  unfold RWalk.Linked
  rw [RWalk.compose_first]

open Classical in
/-- **The entries of a family of terms on the data** ((W1) at `y = c₋` with the input `δ_{c'}Z`, whose block norms
are `‖Z‖` at `c'₋` and `0` elsewhere): `‖𝒦_ι[c, c']Z‖ ≤ b_ιa_{c₋}^pe^{-δd_{ω(ι)}(c₋, c'₋)}‖Z‖`. -/
lemma entry_le_of_family (hRM : S.L ≤ S.R * S.L ^ S.mM) {B δ : ℝ} {p : ℤ} {I : Type*} {ω : I → RWalk hD RW}
    {b : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (ι : I) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) :
    ‖entry (K ι Φ) c c' Z‖ ≤ b ι * vectorBlockSpacing S (cm c) ^ p *
      Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  have hap : 0 ≤ b ι * vectorBlockSpacing S (cm c) ^ p :=
    mul_nonneg (h.b_nonneg ι) (zpow_nonneg (vectorBlockSpacing_pos S _).le p)
  have hRHS : 0 ≤ b ι * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ :=
    mul_nonneg (mul_nonneg hap (Real.exp_pos _).le) (norm_nonneg Z)
  have hy : (layerInitialCenter c).1 = cm c := layerInitialCenter_val S hRM c
  have hy' : (layerInitialCenter c').1 = cm c' := layerInitialCenter_val S hRM c'
  have h1 : ‖entry (K ι Φ) c c' Z‖ ≤
      (dataKind (N := N) S).blk Φ.U (K ι Φ (Pi.single c' Z)) (layerInitialCenter c) :=
    le_dataKind_blk S Φ.U (K ι Φ (Pi.single c' Z)) rfl
  by_cases hfirst : (layerInitialCenter c).1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  · -- the block norms of the input `δ_{c'}Z`: at most `‖Z‖` at `c'₋`, `0` elsewhere
    have hf_blk : ∀ y', (dataKind (N := N) S).blk Φ.U (Pi.single c' Z) y' ≤
        if layerInitialCenter c' = y' then ‖Z‖ else 0 := by
      intro y'
      refine dataKind_blk_le S Φ.U _ y' (fun c'' hc'' => ?_) (by split_ifs <;> simp)
      by_cases hc : c'' = c'
      · rw [hc] at hc''
        rw [if_pos hc'', hc, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hc, norm_zero]
        split_ifs <;> simp
    have h2 := h.bound ι Φ hΦ (Pi.single c' Z) (layerInitialCenter c) hfirst
    refine h1.trans (h2.trans ?_)
    rw [hy]
    have hsum : ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ * (ω ι).dist (cm c) y'.1)) * (dataKind (N := N) S).blk Φ.U (Pi.single c' Z) y' ≤
        Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
      calc _ ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            (if layerInitialCenter c' = y' then Real.exp (-(δ * (ω ι).dist (cm c) y'.1)) * ‖Z‖ else 0) :=
            Finset.sum_le_sum fun y' _ => by
              have := mul_le_mul_of_nonneg_left (hf_blk y') (Real.exp_pos (-(δ * (ω ι).dist (cm c) y'.1))).le
              split_ifs at this ⊢ <;> simpa using this
        _ ≤ Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
            rw [Finset.sum_ite_eq]
            split_ifs
            · exact le_of_eq (by rw [hy'])
            · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg Z)
    calc b ι * vectorBlockSpacing S (cm c) ^ p * _
        ≤ b ι * vectorBlockSpacing S (cm c) ^ p * (Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) :=
          mul_le_mul_of_nonneg_left hsum hap
      _ = _ := by ring
  · have h0 := h.vanishes_first ι Φ hΦ (Pi.single c' Z) (layerInitialCenter c) hfirst
    rw [h0] at h1
    exact h1.trans hRHS

end General

section Triples

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {IQ IG IQs : Type} (ωQ : IQ → RWalk hD RW) (ωG : IG → RWalk hD RW) (ωQs : IQs → RWalk hD RW)

/-- The linked triples `(ι, ι', ι'')`: `ω(ι)` linked to `ω(ι')`, `ω(ι')` to `ω(ι'')`. -/
abbrev TripleIdx := {t : IQ × IG × IQs // (ωQ t.1).Linked (ωG t.2.1) ∧ (ωG t.2.1).Linked (ωQs t.2.2)}

/-- The nested pairs of `lem:walk-expansion-product`(i) applied twice. -/
abbrev NestedIdx := {x : IQ × {q : IG × IQs // (ωG q.1).Linked (ωQs q.2)} //
  (ωQ x.1).Linked (RWalk.compose x.2.2)}

/-- **The walk of a triple**: `ω(ι)ω(ι')ω(ι'')`. -/
def tripleWalk (t : TripleIdx ωQ ωG ωQs) : RWalk hD RW :=
  RWalk.compose ((RWalk.linked_compose_iff t.2.2).mpr t.2.1)

lemma tripleWalk_cubes (t : TripleIdx ωQ ωG ωQs) :
    (tripleWalk ωQ ωG ωQs t).cubes = (ωQ t.1.1).cubes ++ (ωG t.1.2.1).cubes ++ (ωQs t.1.2.2).cubes :=
  (List.append_assoc _ _ _).symm

/-- The linked triples are the nested pairs. -/
def tripleEquiv : TripleIdx ωQ ωG ωQs ≃ NestedIdx ωQ ωG ωQs where
  toFun t := ⟨(t.1.1, ⟨(t.1.2.1, t.1.2.2), t.2.2⟩), (RWalk.linked_compose_iff t.2.2).mpr t.2.1⟩
  invFun x := ⟨(x.1.1, x.1.2.1.1, x.1.2.1.2), (RWalk.linked_compose_iff x.1.2.2).mp x.2, x.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {ωQ ωG ωQs}
variable {β δ₀ Clf Bw' : ℝ} {bQ : IQ → ℝ} {bG : IG → ℝ} {bQs : IQs → ℝ}
  {KQ : IQ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  {KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  {KQs : IQs → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}

/-- **`G·Q^*h̄²`** (`lem:walk-expansion-product`(i), `p' = 0`, rate `δ₀/4`). -/
lemma inner_family (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ₀ : 0 < δ₀)
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hG : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωG bG KG)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs) :
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 4) * countN2 S.L RW * Bw' * Clf) 1 (δ₀ / 8)
      (fun x : {q : IG × IQs // (ωG q.1).Linked (ωQs q.2)} => RWalk.compose x.2)
      (fun x => (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * bG x.1.1 * bQs x.1.2)
      (fun x Φ => (KG x.1.1 Φ).comp (KQs x.1.2 Φ)) := by
  have hp0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ₀ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    positivity
  exact (prod_family hsep hG hQs (dataKind_isBlockNorm S (L_le_RM hR)) sourceKind1_isBlockNorm
    (by positivity) hr4 hp0).congr_params (by simp only [Int.natAbs_zero, pow_zero, mul_one]) (by norm_num)
    (by ring)

/-- **`lem:block-walks`(i), the family**: the products `Qh²·G·Q^*h̄²` of the linked triples form a family from data
to data with `(C_Y, 2, δ₀/16)`. -/
theorem block_walks_family (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ₀ : 0 < δ₀)
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr8 : (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hQ : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hG : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωG bG KG)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs) :
    ∃ bY : TripleIdx ωQ ωG ωQs → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
        Clf ^ 2 * Bw') 2 (δ₀ / 16) (tripleWalk ωQ ωG ωQs) bY
      (fun t Φ => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))) := by
  have hp1 : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_one, abs_one, mul_one]
    exact hlog
  have hout := (prod_family hsep (hQ.mono_rate (fieldKind1_isBlockNorm β).nonneg (by linarith))
    (inner_family hsep hδ₀ hr4 hG hQs) (dataKind_isBlockNorm S (L_le_RM hR)) (fieldKind1_isBlockNorm β)
    (by positivity) hr8 hp1).congr_params
      (B' := (S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
        Clf ^ 2 * Bw') (p' := 2) (δ' := δ₀ / 16)
      (by simp only [Int.natAbs_one, pow_one]; ring) (by norm_num) (by ring)
  exact ⟨_, hout.equiv (tripleEquiv ωQ ωG ωQs)⟩

/-- **`lem:block-walks`(i), the expansion**: where the factors are expansions of `Q`, `G`, `Q^*`, the products of the
triples are an expansion of `QGQ^*`. -/
theorem block_walks_expansion (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ₀ : 0 < δ₀)
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr8 : (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hQ : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hG : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωG bG KG)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs)
    (Φ : Quad S N) (Qop : Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat))
    (Gop : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (Qsop : (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)) (hΦ : Admissible hD RW 𝔔 Set.univ Φ)
    (hEQ : IsWalkExpansion KQ Φ Qop) (hEG : IsWalkExpansion KG Φ Gop) (hEQs : IsWalkExpansion KQs Φ Qsop) :
    IsWalkExpansion (fun (t : TripleIdx ωQ ωG ωQs) Φ => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ).comp (KQs t.1.2.2 Φ)))
      Φ (Qop.comp (Gop.comp Qsop)) := by
  have hp0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ₀ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    positivity
  have hp1 : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_one, abs_one, mul_one]
    exact hlog
  have e1 := prod_expansion hsep hG hQs (dataKind_isBlockNorm S (L_le_RM hR)) sourceKind1_isBlockNorm
    (fieldKind1_isBlockNorm β) (by positivity) hr4 hp0 Φ Gop Qsop hΦ hEG hEQs
  have e2 := prod_expansion hsep (hQ.mono_rate (fieldKind1_isBlockNorm β).nonneg (by linarith))
    (inner_family hsep hδ₀ hr4 hG hQs) (dataKind_isBlockNorm S (L_le_RM hR)) (fieldKind1_isBlockNorm β)
    (dataKind_isBlockNorm S (L_le_RM hR)) (by positivity) hr8 hp1 Φ Qop (Gop.comp Qsop) hΦ hEQ e1
  exact e2.equiv (tripleEquiv ωQ ωG ωQs)

end Triples

end WalkFamilies
end CoreLean

end
