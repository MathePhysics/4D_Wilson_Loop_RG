module

public import CoreLean.WalkCalculusSep

@[expose] public section

/-! # `lem:walk-calculus`(ii): the families of the products

BALABAN_CORE.tex, l. 9838–9853. `optA`: the restriction `1_Y` or the identity, with its properties
(`optA_blk_le`, `optA_vanish`, `optA_rest`, `optA_act`). `chainS_family`: the products of the linked tuples, with the
composed walks and the numbers `(c₁L^S)^mΠb_i`, form a family with `((c₁L^SN'')^mΠB_i, Σp_i, δ/2)` — (W1) from
`chainS_bound`, the input read on the last cube by `chainComp_reads`, (W2) by `chainComp_analyticAt` and
`chainComp_intertwine`, (W3) by `chain_majorant`. `chainS_family_sep`: with the separation `D` of `Y_i` and `Y_k`, the
same with the factor `e^{-δD/4}` and the rate `δ/4` (`chain_bound_sep`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity WalkProduct

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The restriction `1_Y` for `Y = some Ys`, the identity for `none`. -/
def optA {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : Set Fine → E →L[ℂ] E)
    (Y : Option (Set (WalkLocal.Bp S))) : E →L[ℂ] E :=
  match Y with
  | none => ContinuousLinearMap.id ℂ E
  | some Ys => R (⋃ y ∈ Ys, (blockOf y : Set Fine))

lemma optA_blk_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E)
    (R : Set Fine → E →L[ℂ] E) (hR : ∀ X f, R X f = κ.rest X f)
    (hn : ∀ U f y, 0 ≤ κ.blk U f y) (Y : Option (Set (WalkLocal.Bp S)))
    (hY : Y.isSome → κ.RestrictsBlocks) (U : Config N (SequenceAverages.N0 S)) (g : E) (y : WalkLocal.Bp S) :
    κ.blk U (optA R Y g) y ≤ κ.blk U g y := by
  rcases Y with _ | Ys
  · exact le_refl _
  · show κ.blk U (R _ g) y ≤ _
    rw [hR, hY rfl U Ys g y]
    split_ifs
    · exact le_rfl
    · exact hn U g y

lemma optA_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E)
    (R : Set Fine → E →L[ℂ] E) (hR : ∀ X f, R X f = κ.rest X f) (Y : Option (Set (WalkLocal.Bp S)))
    (hY : Y.isSome → κ.RestrictsBlocks) (U : Config N (SequenceAverages.N0 S)) (g : E) (y : WalkLocal.Bp S)
    (hy : y ∉ {y | inOpt Y y}) : κ.blk U (optA R Y g) y = 0 := by
  rcases Y with _ | Ys
  · exact absurd trivial hy
  · show κ.blk U (R _ g) y = 0
    rw [hR, hY rfl U Ys g y, if_neg (show y ∉ Ys from hy)]

lemma optA_rest {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E)
    (R : Set Fine → E →L[ℂ] E) (hR : ∀ X f, R X f = κ.rest X f) (Y : Option (Set (WalkLocal.Bp S)))
    (hY : Y.isSome → ∀ X X' f, κ.rest X (κ.rest X' f) = κ.rest X' (κ.rest X f)) (X : Set Fine) (g : E) :
    optA R Y (κ.rest X g) = κ.rest X (optA R Y g) := by
  rcases Y with _ | Ys
  · rfl
  · show R _ (κ.rest X g) = κ.rest X (R _ g)
    rw [hR, hR]
    exact hY rfl _ _ _

lemma optA_act {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E)
    (R : Set Fine → E →L[ℂ] E) (hR : ∀ X f, R X f = κ.rest X f) (Y : Option (Set (WalkLocal.Bp S)))
    (hY : Y.isSome → ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f, κ.rest X (κ.act u f) = κ.act u (κ.rest X f))
    (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (g : E) : optA R Y (κ.act u g) = κ.act u (optA R Y g) := by
  rcases Y with _ | Ys
  · rfl
  · show R _ (κ.act u g) = κ.act u (R _ g)
    rw [hR, hR]
    exact hY rfl _ _ _

/-- The linking of consecutive indices as in the statement is `ChainLinked`. -/
lemma linked_iff_chain {m : ℕ} {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (ι : ∀ i, I i) :
    (∀ i j : Fin (m + 1), j.1 = i.1 + 1 → (ω i (ι i)).Linked (ω j (ι j))) ↔ ChainLinked ω ι := by
  constructor
  · intro h i
    exact h i.castSucc i.succ (by simp)
  · intro h i j hij
    have hi : i.1 < m := by omega
    have e1 : i = (⟨i.1, hi⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : j = (⟨i.1, hi⟩ : Fin m).succ := Fin.ext (by simp [hij])
    rw [e1, e2]
    exact h ⟨i.1, hi⟩

open Classical in
/-- **The family of the products of the linked tuples** (`lem:walk-calculus`(ii)): with the composed walks, the
numbers `c^mΠ_ib_i(ι_i)`, `c = c₁(¼, δ)L^S`, the constants `((cN'')^mΠ_iB_i, Σ_ip_i, δ/2)`. -/
theorem chainS_family {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (m : ℕ) {E : Fin (m + 2) → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (hκ : ∀ i U f y, 0 ≤ (κ i).blk U f y)
    {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ) (p : Fin (m + 1) → ℤ)
    (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (A : (∀ i, I i) → ∀ l, E l →L[ℂ] E l) (hAblk : ∀ ι l U g y, (κ l).blk U (A ι l g) y ≤ (κ l).blk U g y)
    (hArest : ∀ ι X g, A ι (Fin.last (m + 1)) ((κ (Fin.last (m + 1))).rest X g) =
      (κ (Fin.last (m + 1))).rest X (A ι (Fin.last (m + 1)) g))
    (hAact : ∀ ι l (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) g, A ι l ((κ l).act u g) = (κ l).act u (A ι l g)) :
    IsWalkFamily G (κ (Fin.last (m + 1))) (κ 0) 𝔔
      (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ m * ∏ i, B i) (∑ i, p i) (δ / 2)
      (fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1)
      (fun ι => ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i, b i (ι.1 i))
      (fun ι Φ => chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ)) := by
  set c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
  have hc : 0 ≤ c := mul_nonneg (c1_nonneg _ _) (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le _)) _)
  -- the admissibility of the factors
  have hadm : ∀ (ι : {ι : ∀ i, I i // ChainLinked ω ι}) Φ,
      Admissible hD RW 𝔔 (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1.X Φ → ∀ i,
        Admissible hD RW 𝔔 (ω i (ι.1 i)).X Φ := fun ι Φ hΦ i =>
    hΦ.mono (by rw [chainWalkS_X]; exact Set.subset_iUnion (fun i => (ω i (ι.1 i)).X) i)
  refine ⟨fun ι => mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg fun i _ => (hK i).b_nonneg _),
    fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' h => ?_,
    fun ι U v W _ _ φ hv hΦ => ?_, fun ι Φ u hu hΦ hΦ' f => ?_, fun q r s hs => ?_⟩
  · -- (W1) the input is read on the last cube
    rw [chainWalkS_last]
    exact chainComp_reads m E (A ι.1) (fun i => K i (ι.1 i) Φ) _ (fun x => hArest ι.1 _ x)
      (fun x => (hK (Fin.last m)).reads_last (ι.1 (Fin.last m)) Φ (hadm ι Φ hΦ _) x) f
  · -- (W1) the output vanishes off the first cube
    have hbd := chainS_bound (hD := hD) hδ hr1 hlog Φ.U m E κ (fun i f y => hκ i _ f y) (A ι.1)
      (fun l g y => hAblk ι.1 l Φ.U g y) (fun i => K i (ι.1 i) Φ) (fun i => ω i (ι.1 i)) (fun i => ι.2 i)
      (fun i => b i (ι.1 i)) (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hadm ι Φ hΦ i)) hp
    exact (bound_of_Bound ((boundW_zero_iff _).1 hbd)).1 f y hy
  · -- (W1) the bound
    have hbd := chainS_bound (hD := hD) hδ hr1 hlog Φ.U m E κ (fun i f y => hκ i _ f y) (A ι.1)
      (fun l g y => hAblk ι.1 l Φ.U g y) (fun i => K i (ι.1 i) Φ) (fun i => ω i (ι.1 i)) (fun i => ι.2 i)
      (fun i => b i (ι.1 i)) (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hadm ι Φ hΦ i)) hp
    exact (bound_of_Bound ((boundW_zero_iff _).1 hbd)).2 f y hy
  · -- (W2) locality
    show chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) = chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ')
    congr 1
    funext i
    refine (hK i).local_quad _ Φ Φ' (h.mono ?_)
    rw [chainWalkS_X]
    exact Set.subset_iUnion (fun i => (ω i (ι.1 i)).X) i
  · -- (W2) holomorphy
    exact chainComp_analyticAt 0 (m + 1) E (A ι.1) (fun w i => K i (ι.1 i) (Quad.move U (v + φ w)))
      (fun i => (hK i).holo (ι.1 i) U v φ hv (hadm ι _ hΦ i))
  · -- (W2) covariance
    exact chainComp_intertwine (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) (fun i => K i (ι.1 i) (Φ.gauge u))
      (fun l => (κ l).act u) (fun l g => hAact ι.1 l u g)
      (fun i x => (hK i).covariant (ι.1 i) Φ u hu (hadm ι Φ hΦ i) (hadm ι _ hΦ' i) x) f
  · -- (W3)
    have hinj : Set.InjOn (fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => ι.1) (s : Set _) :=
      fun ι _ ι' _ h => Subtype.ext h
    have hB : ∀ i, 0 ≤ B i := fun i => by
      have h := (hK i).majorant (Classical.arbitrary _) 0 ∅ (by simp)
      simpa using h
    have hmaj := chain_majorant hsep m I ω b B (fun i ι => (hK i).b_nonneg ι) hB
      (fun i q r s hs => (hK i).majorant q r s hs) q r (s.image fun ι => ι.1) (fun ι hι => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι
        refine ⟨x.2, ?_⟩
        rw [← (chainWalkS m (fun i => ω i (x.1 i)) (fun i => x.2 i)).2]
        exact hs x hx)
    rw [Finset.sum_image hinj] at hmaj
    calc ∑ ι ∈ s, c ^ m * ∏ i, b i (ι.1 i) = c ^ m * ∑ ι ∈ s, ∏ i, b i (ι.1 i) := (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ m * (countN2 S.L RW ^ m * ∏ i, B i) := mul_le_mul_of_nonneg_left hmaj (pow_nonneg hc _)
      _ = (c * countN2 S.L RW) ^ m * ∏ i, B i := by rw [mul_pow]; ring

open Classical in
/-- **The family with the separation of `Y_i` and `Y_k`** (`lem:walk-calculus`(ii)): if `d(y, y') ≥ D` for
`y ∈ Z_i`, `y' ∈ Z_k`, `i < k`, and the outputs of `A_i`, `A_k` vanish off `Z_i`, `Z_k`, the products of the linked
tuples form a family with the numbers and the constant multiplied by `e^{-δD/4}` and the rate `δ/4`. -/
theorem chainS_family_sep {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (m : ℕ) {E : Fin (m + 2) → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (hκ : ∀ i U f y, 0 ≤ (κ i).blk U f y)
    {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ) (p : Fin (m + 1) → ℤ)
    (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (A : (∀ i, I i) → ∀ l, E l →L[ℂ] E l) (hAblk : ∀ ι l U g y, (κ l).blk U (A ι l g) y ≤ (κ l).blk U g y)
    (hArest : ∀ ι X g, A ι (Fin.last (m + 1)) ((κ (Fin.last (m + 1))).rest X g) =
      (κ (Fin.last (m + 1))).rest X (A ι (Fin.last (m + 1)) g))
    (hAact : ∀ ι l (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) g, A ι l ((κ l).act u g) = (κ l).act u (A ι l g))
    (Zs : (∀ i, I i) → Fin (m + 2) → Set (Bp S))
    (hAvan : ∀ ι l U g y, y ∉ Zs ι l → (κ l).blk U (A ι l g) y = 0)
    (i k : Fin (m + 2)) (D : ℝ) (hik : i < k) (hD0 : 0 ≤ D)
    (hZD : ∀ ι : {ι : ∀ i, I i // ChainLinked ω ι}, ∀ y ∈ Zs ι.1 i, ∀ y' ∈ Zs ι.1 k, D ≤ S.dF y.1 y'.1) :
    IsWalkFamily G (κ (Fin.last (m + 1))) (κ 0) 𝔔
      (Real.exp (-(δ * D / 4)) * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ m *
        ∏ i, B i)) (∑ i, p i) (δ / 4)
      (fun ι : {ι : ∀ i, I i // ChainLinked ω ι} => (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1)
      (fun ι => Real.exp (-(δ * D / 4)) * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i, b i (ι.1 i)))
      (fun ι Φ => chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ)) := by
  have hF := chainS_family (G := G) (𝔔 := 𝔔) hsep hδ hr1 hlog m κ hκ ω b B p K hK hp A hAblk hArest hAact
  have hadm : ∀ (ι : {ι : ∀ i, I i // ChainLinked ω ι}) Φ,
      Admissible hD RW 𝔔 (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1.X Φ → ∀ i,
        Admissible hD RW 𝔔 (ω i (ι.1 i)).X Φ := fun ι Φ hΦ i =>
    hΦ.mono (by rw [chainWalkS_X]; exact Set.subset_iUnion (fun i => (ω i (ι.1 i)).X) i)
  have he : Real.exp (-(δ / 4 * D)) = Real.exp (-(δ * D / 4)) := by ring_nf
  have hik' : (i : ℤ) < (k : ℤ) := by exact_mod_cast hik
  -- the bound of a term with the separation
  have hbd : ∀ (ι : {ι : ∀ i, I i // ChainLinked ω ι}) Φ, Admissible hD RW 𝔔
      (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1.X Φ →
      Bound (retainedCompositionSetting S) (walksB hD) ((κ (Fin.last (m + 1))).blk Φ.U) ((κ 0).blk Φ.U)
        (chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ))
        (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => ι.2 i)).1.toCL
        (Real.exp (-(δ * D / 4)) * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i, b i (ι.1 i)))
        (∑ i, p i) (δ / 4) 0 := by
    intro ι Φ hΦ
    have h := chain_bound_sep (hD := hD) hδ hr1 hlog hD0 Φ.U (hZD ι) m E κ (fun i f y => hκ i _ f y) (A ι.1)
      (fun l g y => hAblk ι.1 l Φ.U g y) (fun i => K i (ι.1 i) Φ) (fun i => ω i (ι.1 i)) (fun i => ι.2 i)
      (fun i => b i (ι.1 i)) (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hadm ι Φ hΦ i)) hp
      (i : ℤ) (k : ℤ) hik' (by have := k.2; omega)
      (fun l hl g y hy => hAvan ι.1 l Φ.U g y (by rwa [show l = k from Fin.ext (by exact_mod_cast hl)]))
      (fun l hl g y hy => hAvan ι.1 l Φ.U g y (by rwa [show l = i from Fin.ext (by exact_mod_cast hl)]))
    have e1 : sepFac δ D (i : ℤ) 0 = Real.exp (-(δ / 4 * D)) := by unfold sepFac; rw [if_pos (by omega)]
    have e2 : sepRate δ (k : ℤ) 0 = δ / 4 := by unfold sepRate; rw [if_neg (by omega)]
    have e3 : sepKappa δ (i : ℤ) (k : ℤ) 0 = 0 := by unfold sepKappa; rw [if_neg (by omega)]
    rw [e1, e2, e3, he] at h
    exact (boundW_zero_iff _).1 h
  refine ⟨fun ι => mul_nonneg (Real.exp_pos _).le (hF.b_nonneg ι), hF.reads_last,
    fun ι Φ hΦ f y hy => (bound_of_Bound (hbd ι Φ hΦ)).1 f y hy,
    fun ι Φ hΦ f y hy => (bound_of_Bound (hbd ι Φ hΦ)).2 f y hy, hF.local_quad, hF.holo, hF.covariant,
    fun q r s hs => ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF.majorant q r s hs) (Real.exp_pos _).le

end WalkFamilies
end CoreLean

end
