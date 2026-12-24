module

public import CoreLean.WalkCalculusCount

@[expose] public section

/-! # `lem:walk-calculus`(ii), (W4): the products of the linked tuples are summable

BALABAN_CORE.tex, proof of `lem:walk-calculus`(ii), l. 9853: "at a pair at which the families are expansions, the
series of the products converges absolutely in the block norms by (W1) and (W3)". `chain_numb_summable`: the numbers
`c^mΠ_ib_i(ι_i)` of the linked tuples are summable (`chain_majorant` at each of the finitely many keys).
`chain_summable`: by `chainS_bound` the block norms of a term are at most its number times
`Σ_ya_y^{Σp}·Σ_{y'}[f]_{y'}`, the norm is dominated by the block norms, and so the terms are summable. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity WalkProduct

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The numbers of the linked tuples are summable** (`lem:walk-calculus`(ii), (W4)): every finite sum of
`c^mΠ_ib_i(ι_i)` over linked tuples is at most `c^m·#keys·N''^mΠ_iB_i` (`chain_majorant` at each key). -/
lemma chain_numb_summable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ c : ℝ} (hc : 0 ≤ c) (m : ℕ) {E : Fin (m + 2) → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] (κ : ∀ i, ObjKind (N := N) (S := S) (E i))
    {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ) (p : Fin (m + 1) → ℤ)
    (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i)) :
    Summable fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => c ^ m * ∏ i, b i (ι.1 i) := by
  have hb : ∀ i ι, 0 ≤ b i ι := fun i ι => (hK i).b_nonneg ι
  have hB : ∀ i, 0 ≤ B i := fun i => by
    have h := (hK i).majorant (Classical.arbitrary _) 0 ∅ (by simp)
    simpa using h
  have hN : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  have hmaj : ∀ i (q : Cube S hM hR) (r : ℕ) (s : Finset (I i)), (∀ ι ∈ s, (ω i ι).first = (q, r)) →
      ∑ ι ∈ s, b i ι ≤ B i := fun i q r s hs => (hK i).majorant q r s hs
  refine summable_of_sum_le (fun ι => mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg fun i _ => hb i _))
    (c := c ^ m * (Fintype.card (Cube S hM hR × Fin (RW + 1)) * (countN2 S.L RW ^ m * ∏ i, B i))) fun u => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => (ω 0 (ι.1 0)).key)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hk : ∀ k : Cube S hM hR × Fin (RW + 1),
      ∑ ι ∈ u with (ω 0 (ι.1 0)).key = k, ∏ i, b i (ι.1 i) ≤ countN2 S.L RW ^ m * ∏ i, B i := by
    intro k
    have hinj : Set.InjOn (fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => ι.1)
        ((u.filter fun ι => (ω 0 (ι.1 0)).key = k : Finset _) : Set _) := fun ι _ ι' _ h => Subtype.ext h
    rw [← Finset.sum_image (f := fun ι : ∀ i, I i => ∏ i, b i (ι i)) hinj]
    refine chain_majorant hsep m I ω b B hb hB hmaj k.1 k.2 _ fun ι hι => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι
    refine ⟨x.2, ?_⟩
    have hkey := (Finset.mem_filter.mp hx).2
    simp only [RWalk.key] at hkey
    rw [← hkey]
  calc ∑ k : Cube S hM hR × Fin (RW + 1), ∑ ι ∈ u with (ω 0 (ι.1 0)).key = k, ∏ i, b i (ι.1 i)
      ≤ ∑ _k : Cube S hM hR × Fin (RW + 1), countN2 S.L RW ^ m * ∏ i, B i := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- **The products of the linked tuples are summable** (`lem:walk-calculus`(ii), (W4)): by `chainS_bound` the block
norms of a term are at most its number times `Σ_ya_y^{Σp}·Σ_{y'}[f]_{y'}`, the norm is dominated by the block norms,
and the numbers are summable (`chain_numb_summable`). -/
theorem chain_summable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (m : ℕ) {E : Fin (m + 2) → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (hκ : ∀ i, (κ i).IsBlockNorm)
    {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ) (p : Fin (m + 1) → ℤ)
    (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (A : (∀ i, I i) → ∀ l, E l →L[ℂ] E l) (hA : ∀ ι l U g y, (κ l).blk U (A ι l g) y ≤ (κ l).blk U g y)
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (f : E (Fin.last (m + 1))) :
    Summable fun ι : {ι : ∀ i, I i // ChainLinked ω ι} =>
      chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) f := by
  haveI : CompleteSpace (E 0) := FiniteDimensional.complete ℂ _
  set c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
  have hc : 0 ≤ c := mul_nonneg (c1_nonneg _ _) (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le _)) _)
  have hsum := chain_numb_summable (G := G) (𝔔 := 𝔔) hsep hc m κ ω b B p K hK
  obtain ⟨C0, hC0⟩ := (hκ 0).dominates Φ.U
  set Bs := retainedCompositionSetting S
  set P : ℤ := ∑ i, p i
  set Ma : ℝ := ∑ y : Bp S, Bs.a (Bs.j y) ^ P
  set F : ℝ := ∑ y : Bp S, (κ (Fin.last (m + 1))).blk Φ.U f y
  have hMa : 0 ≤ Ma := Finset.sum_nonneg fun y _ => (zpow_pos (Bs.a_pos _) _).le
  have hF : 0 ≤ F := Finset.sum_nonneg fun y _ => (hκ _).nonneg _ _ _
  set K' : ℝ := max C0 0 * (Fintype.card (Bp S) * (Ma * F))
  refine Summable.of_norm_bounded (hsum.mul_left K') fun ι => ?_
  -- the bound of the term
  have hbd := chainS_bound (hD := hD) hδ hr1 hlog Φ.U m E κ (fun i f y => (hκ i).nonneg _ _ _) (A ι.1)
    (fun l g y => hA ι.1 l Φ.U g y) (fun i => K i (ι.1 i) Φ) (fun i => ω i (ι.1 i)) ι.2 (fun i => b i (ι.1 i))
    (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hΦ.mono (Set.subset_univ _))) hp f
  set T := chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) f
  set nb := c ^ m * ∏ i, b i (ι.1 i)
  have hnb : 0 ≤ nb := mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg fun i _ => (hK i).b_nonneg _)
  have hy : ∀ y, (κ 0).blk Φ.U T y ≤ nb * (Ma * F) := by
    intro y
    by_cases h : y ∈ (walksB hD).first (chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL
    · refine (hbd.2 y h).trans ?_
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
      have h1 : Bs.a (Bs.j y) ^ P ≤ Ma :=
        Finset.single_le_sum (f := fun y => Bs.a (Bs.j y) ^ P) (fun y _ => (zpow_pos (Bs.a_pos _) _).le)
          (Finset.mem_univ y)
      have h2 : ∑ y' ∈ (walksB hD).last (chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL,
          Real.exp (-(δ / 2 * (walksB hD).dw (chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL y y')) *
            (κ (Fin.last (m + 1))).blk Φ.U f y' ≤ F := by
        refine (Finset.sum_le_sum fun y' _ => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun y' => (hκ _).nonneg _ _ _)
        have hd := ((S.dF_nonneg y.1 y'.1).trans ((chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL.dF_le y.1 y'.1))
        have he : Real.exp (-(δ / 2 * (walksB hD).dw (chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL y y')) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (walksB hD).dw (chainWalkS m (fun i => ω i (ι.1 i)) ι.2).1.toCL y y' := hd
            nlinarith)
        calc _ ≤ 1 * (κ (Fin.last (m + 1))).blk Φ.U f y' :=
              mul_le_mul_of_nonneg_right he ((hκ _).nonneg _ _ _)
          _ = _ := one_mul _
      calc nb * Bs.a (Bs.j y) ^ P * ∑ y' ∈ _, _ ≤ nb * Ma * F :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hnb) h2 (Finset.sum_nonneg fun y' _ =>
              mul_nonneg (Real.exp_pos _).le ((hκ _).nonneg _ _ _)) (mul_nonneg hnb hMa)
        _ = _ := by ring
    · rw [hbd.1 y h]
      exact mul_nonneg hnb (mul_nonneg hMa hF)
  have hT : ‖T‖ ≤ max C0 0 * ∑ y, (κ 0).blk Φ.U T y :=
    (hC0 T).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun y _ => (hκ 0).nonneg _ _ _))
  calc ‖T‖ ≤ max C0 0 * ∑ y, (κ 0).blk Φ.U T y := hT
    _ ≤ max C0 0 * ∑ _y : Bp S, nb * (Ma * F) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hy y) (le_max_right _ _)
    _ = K' * nb := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end WalkFamilies
end CoreLean

end
