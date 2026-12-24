module

public import CoreLean.GX8
public import CoreLean.WalkCalculusFinal

@[expose] public section

/-! # `lem:g-walks`: products with several factors of one cube

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971–9984): the families (G3)–(G11) are products
by `lem:walk-calculus`(ii) of the global families (`DG'_ω`, `Q'G'_ω`, `𝒞`, …) and of the terms of one cube (`𝒵^P_□`,
`𝒜_□`, `ρ₁`, `𝒢_□`, …), with restrictions (`χ`, `χ_□`, `1 - χ`, `1_{Y^h_□}`) depending on the cube `□`; "the families are
expansions of the sums over `□` of the operators of the identities above". A product contains up to three factors of the
cube `□` (in (G4): `𝒵^P_□`, the restrictions `χ` around `𝒞`, and `𝒢_□`), so the products of `lem:walk-calculus`(ii), over
all linked tuples, contain the cross terms of different cubes, and their sum is not `Σ_□` of the operator of `□`. The
family is the set of the *diagonal* tuples, those whose factors of one cube all carry the same cube, a sub-family of the
product of `lem:walk-calculus`(ii) (`IsWalkFamily.subtypeP`: the majorant (W3) is a sum over a subset). Its expansion is
formed for each cube `q`: `lem:walk-calculus`(ii) is applied with each family of one cube cut down to its terms at `q`
(`IsWalkFamily.filterP`), the restrictions those of `q`; its products are the diagonal products at `q` and `0` otherwise
(`chainComp_eq_zero`), and the expansions are added over the finitely many `q`.
* `ObjKind.IsBlockNorm.blk_zero`, `IsWalkFamily.filterP`, `IsWalkFamily.subtypeP`, `chainComp_eq_zero`;
* `restA`, `LinkedT`, `DiagIdx`, `prod_diag`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **A block norm vanishes at `0`.** -/
lemma ObjKind.IsBlockNorm.blk_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : ObjKind (N := N) (S := S) E} (h : κ.IsBlockNorm) (U : Config N (SequenceAverages.N0 S)) (y : Bp S) :
    κ.blk U 0 y = 0 := by
  have := h.smul U 0 0 y
  simpa using this

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ}

/-- **The terms of the indices with a property `P`, the others replaced by `0`**, form a family with the same
constants, for a kind of the outputs with block norms and `act u 0 = 0`. -/
theorem IsWalkFamily.filterP {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₂ : κ₂.IsBlockNorm)
    (hact : ∀ u, κ₂.act u 0 = 0) (P : I → Prop) [DecidablePred P] :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω (fun ι => if P ι then b ι else 0) (fun ι Φ => if P ι then K ι Φ else 0) := by
  refine ⟨fun ι => ?_, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hE => ?_, fun ι U v W _ _ φ hv hΦ => ?_, fun ι Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.b_nonneg ι
    · simp only [if_neg hι, le_refl]
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.reads_last ι Φ hΦ f
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.vanishes_first ι Φ hΦ f y hy
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
      exact hκ₂.blk_zero _ _
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.bound ι Φ hΦ f y hy
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply, zero_mul]
      exact (hκ₂.blk_zero _ _).le
  · by_cases hι : P ι
    · simp only [if_pos hι]
      rw [h.local_quad ι Φ Φ' hE]
    · simp only [if_neg hι]
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.holo ι U v φ hv hΦ
    · simp only [if_neg hι]
      exact analyticAt_const
  · by_cases hι : P ι
    · simp only [if_pos hι]
      exact h.covariant ι Φ u hu hΦ hΦu f
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
      exact (hact u).symm
  · refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (h.majorant q r s hs)
    by_cases hι : P ι
    · simp only [if_pos hι, le_refl]
    · simp only [if_neg hι]
      exact h.b_nonneg ι

/-- **A sub-family**: the terms of the indices with a property `P` form a family with the same constants. -/
theorem IsWalkFamily.subtypeP {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (P : I → Prop) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ (fun ι : {ι // P ι} => ω ι.1) (fun ι => b ι.1) (fun ι => K ι.1) := by
  refine ⟨fun ι => h.b_nonneg ι.1, fun ι => h.reads_last ι.1, fun ι => h.vanishes_first ι.1,
    fun ι => h.bound ι.1, fun ι => h.local_quad ι.1, fun ι U v W _ _ φ hv hΦ => h.holo ι.1 U v φ hv hΦ,
    fun ι => h.covariant ι.1, fun q r s hs => ?_⟩
  rw [show ∑ ι ∈ s, b ι.1 = ∑ x ∈ s.map (Function.Embedding.subtype P), b x from (Finset.sum_map s (Function.Embedding.subtype P) b).symm]
  refine h.majorant q r _ fun ι hι => ?_
  obtain ⟨ι', hι', rfl⟩ := Finset.mem_map.1 hι
  exact hs ι' hι'

/-- **A composite with a factor `0` is `0`.** -/
theorem chainComp_eq_zero {n : ℕ} {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (A : ∀ i : Fin (n + 1), E i →L[ℂ] E i) (K : ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc)
    (i : Fin n) (h : K i = 0) : chainComp n E A K = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    show (A 0).comp ((K 0).comp (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ))) = 0
    induction i using Fin.cases with
    | zero =>
      refine ContinuousLinearMap.ext fun x => ?_
      show A 0 (K 0 (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) x)) = 0
      rw [h, ContinuousLinearMap.zero_apply]
      exact (A 0).map_zero
    | succ j =>
      refine ContinuousLinearMap.ext fun x => ?_
      show A 0 (K 0 (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) x)) = 0
      rw [ih (fun i => A i.succ) (fun i => K i.succ) j h, ContinuousLinearMap.zero_apply, map_zero]
      exact (A 0).map_zero

/-- The restrictions `A_l` of `lem:walk-calculus`(ii) from the sets `Y_l` (`none`: no restriction). -/
def restA {n : ℕ} {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (Rst : ∀ i, Set Fine → E i →L[ℂ] E i) (Y : Fin (n + 1) → Option (Set (Bp S))) (l : Fin (n + 1)) :
    E l →L[ℂ] E l :=
  match Y l with
  | none => ContinuousLinearMap.id ℂ (E l)
  | some Ys => Rst l (⋃ y ∈ Ys, (blockOf y : Set Fine))

/-- The linked tuples of walks. -/
def LinkedT {n : ℕ} {I : Fin n → Type} (ω : ∀ i, I i → RWalk hD RW) (ι : ∀ i, I i) : Prop :=
  ∀ i j : Fin n, j.1 = i.1 + 1 → (ω i (ι i)).Linked (ω j (ι j))

/-- **The walk of a linked tuple of walks**: the walks in their order (`chainWalkS`). -/
def tupleWalk {n : ℕ} (hn : 1 ≤ n) (w : Fin n → RWalk hD RW)
    (h : ∀ i j : Fin n, j.1 = i.1 + 1 → (w i).Linked (w j)) : RWalk hD RW :=
  (chainWalkS (n - 1) (fun i => w (Fin.cast (by omega) i))
    (fun i => h _ _ (by simp only [Fin.coe_cast, Fin.coe_castSucc, Fin.val_succ]))).1

lemma tupleWalk_cubes {n : ℕ} (hn : 1 ≤ n) (w : Fin n → RWalk hD RW)
    (h : ∀ i j : Fin n, j.1 = i.1 + 1 → (w i).Linked (w j)) :
    (tupleWalk hn w h).cubes = (List.ofFn fun i => (w i).cubes).flatten := by
  unfold tupleWalk
  rw [chainWalkS_cubes]
  exact congrArg List.flatten (List.ofFn_congr (show n - 1 + 1 = n by omega) _)

/-- **The diagonal tuples**: the linked tuples whose factors of one cube (`loc i x = some q`) all carry the cube
`g(ι i₀)` of the factor `i₀`. -/
def DiagIdx {n : ℕ} {I : Fin n → Type} (ω : ∀ i, I i → RWalk hD RW) {Q : Type} (loc : ∀ i, I i → Option Q)
    (i₀ : Fin n) (g : I i₀ → Q) : Type :=
  {j : {ι : ∀ i, I i // LinkedT ω ι} // ∀ i q, loc i (j.1 i) = some q → q = g (j.1 i₀)}

/-- **The products of the diagonal tuples** (`lem:walk-calculus`(ii) restricted to the tuples whose factors of one cube
carry the same cube, the restrictions those of that cube): a family with the constants of the products, with the
separation factor if the restriction sets of every cube are `D` apart, and an expansion of `Σ_q A₀(q)K₀⋯K_{n-1}A_n(q)`,
the factors of one cube taken at `q`. -/
theorem prod_diag (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (n : ℕ) (hn : 2 ≤ n) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (Rst : ∀ i, Set Fine → E i →L[ℂ] E i)
    (hRst : ∀ i X f, Rst i X f = (κ i).rest X f) (hbn : ∀ i, (κ i).IsBlockNorm) (hact : ∀ i u, (κ i).act u 0 = 0)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Bv : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hfam : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (Bv i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    {Q : Type} [Fintype Q] (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (hg : ∀ x, loc i₀ x = some (g x)) (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    (hY : ∀ q l, (Yq q l).isSome → (κ l).RestrictsBlocks ∧
      (∀ X X' f, (κ l).rest X ((κ l).rest X' f) = (κ l).rest X' ((κ l).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f, (κ l).rest X ((κ l).act u f) = (κ l).act u ((κ l).rest X f)) :
      IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔
        (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ (n - 1) * ∏ i, Bv i) (∑ i, p i) (δ / 2)
        (fun ι : DiagIdx ω loc i₀ g => tupleWalk (by omega) (fun i => ω i (ι.1.1 i)) ι.1.2)
        (fun ι => ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ (n - 1) * ∏ i, b i (ι.1.1 i))
        (fun ι Φ => chainComp n E (restA Rst (Yq (g (ι.1.1 i₀)))) fun i => K i (ι.1.1 i) Φ) ∧
      (∀ (i k : Fin (n + 1)) (D : ℝ), i < k → 0 ≤ D →
        (∀ q y y', inOpt (Yq q i) y → inOpt (Yq q k) y' → D ≤ S.dF y.1 y'.1) →
        IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔
          (Real.exp (-(δ * D / 4)) *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ (n - 1) * ∏ i, Bv i))
          (∑ i, p i) (δ / 4) (fun ι : DiagIdx ω loc i₀ g => tupleWalk (by omega) (fun i => ω i (ι.1.1 i)) ι.1.2)
          (fun ι => Real.exp (-(δ * D / 4)) *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ (n - 1) * ∏ i, b i (ι.1.1 i)))
          (fun ι Φ => chainComp n E (restA Rst (Yq (g (ι.1.1 i₀)))) fun i => K i (ι.1.1 i) Φ)) ∧
      ∀ (Φ : Quad S N) (Kop : Q → ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc), Admissible hD RW 𝔔 Set.univ Φ →
        (∀ q i, IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) Φ
          (Kop q i)) →
        IsWalkExpansion (fun (ι : DiagIdx ω loc i₀ g) Φ =>
            chainComp n E (restA Rst (Yq (g (ι.1.1 i₀)))) fun i => K i (ι.1.1 i) Φ) Φ
          (∑ q, chainComp n E (restA Rst (Yq q)) (Kop q)) := by
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  obtain ⟨-, ω', hcub, hF, hSep, -⟩ := hii hsep n hn δ Sc hδ hSc hr1 hlog κ Rst hRst hbn 𝔔 Bv p ω b K hfam hp
    (fun ι => Yq (g (ι i₀))) (fun ι l h => hY _ l h)
  -- the walks of `walk_calculus_T`(ii) are the walks of the tuples
  have hω : ω' = fun ι => tupleWalk (by omega) (fun i => ω i (ι.1 i)) ι.2 := funext fun ι =>
    RWalk.ext_cubes ((hcub ι).trans (tupleWalk_cubes _ _ _).symm)
  subst hω
  refine ⟨hF.subtypeP _, fun i k D hik hD0 hYD => ?_, ?_⟩
  · exact (hSep i k D hik hD0 fun ι y y' hy hy' => hYD _ y y' hy hy').subtypeP _
  intro Φ Kop hΦ hK f
  -- the expansion for one cube `q`
  have hq : ∀ q, HasSum (fun j : {ι : ∀ i, I i // LinkedT ω ι} =>
      if (∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)) ∧ g (j.1 i₀) = q then
        chainComp n E (restA Rst (Yq (g (j.1 i₀)))) (fun i => K i (j.1 i) Φ) f else 0)
      (chainComp n E (restA Rst (Yq q)) (Kop q) f) := by
    intro q
    by_cases hne : Nonempty (∀ i, I i)
    · obtain ⟨ι₀⟩ := hne
      have hfq : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (Bv i) (p i) δ (ω i)
          (fun x => if loc i x = none ∨ loc i x = some q then b i x else 0)
          (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) := fun i =>
        (hfam i).filterP (hbn _) (hact _) _
      obtain ⟨-, -, -, -, -, hE⟩ := hii hsep n hn δ Sc hδ hSc hr1 hlog κ Rst hRst hbn 𝔔 Bv p ω
        (fun i x => if loc i x = none ∨ loc i x = some q then b i x else 0)
        (fun i x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) hfq hp
        (fun _ => Yq q) (fun _ l h => hY q l h)
      have h1 := (hE Φ (Kop q) hΦ (hK q)).2 (fun _ _ _ => rfl) ι₀ f
      refine HasSum.congr_fun h1 fun j => ?_
      by_cases hall : ∀ i, loc i (j.1 i) = none ∨ loc i (j.1 i) = some q
      · have hgq : g (j.1 i₀) = q := by
          rcases hall i₀ with h | h
          · rw [hg] at h; exact absurd h (by simp)
          · rw [hg] at h; exact Option.some_injective _ h
        have hdiag : ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀) := by
          intro i q' hq'
          rcases hall i with h | h
          · rw [h] at hq'; exact absurd hq' (by simp)
          · rw [h] at hq'; rw [hgq]; exact (Option.some_injective _ hq').symm
        rw [if_pos ⟨hdiag, hgq⟩, hgq]
        show chainComp n E (restA Rst (Yq q)) (fun i => K i (j.1 i) Φ) f =
          chainComp n E (restA Rst (Yq q))
            (fun i => if loc i (j.1 i) = none ∨ loc i (j.1 i) = some q then K i (j.1 i) Φ else 0) f
        congr 2
        funext i
        rw [if_pos (hall i)]
      · push_neg at hall
        obtain ⟨i, hi1, hi2⟩ := hall
        have hnd : ¬((∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)) ∧ g (j.1 i₀) = q) := by
          rintro ⟨hd, hgq⟩
          cases h : loc i (j.1 i) with
          | none => exact hi1 h
          | some q' => exact hi2 (by rw [h, hd i q' h, hgq])
        rw [if_neg hnd]
        show (0 : E 0) = chainComp n E (restA Rst (Yq q))
          (fun i => if loc i (j.1 i) = none ∨ loc i (j.1 i) = some q then K i (j.1 i) Φ else 0) f
        rw [chainComp_eq_zero _ _ i (by simp only [if_neg (not_or.2 ⟨hi1, hi2⟩)])]
        rfl
    · rw [not_nonempty_iff, isEmpty_pi] at hne
      obtain ⟨i, hi⟩ := hne
      have hz : Kop q i = 0 := by
        ext g' x
        have := ((hK q i) g').unique hasSum_empty
        rw [this]
        rfl
      haveI : IsEmpty {ι : ∀ i, I i // LinkedT ω ι} := ⟨fun j => hi.false (j.1 i)⟩
      rw [chainComp_eq_zero _ _ i hz]
      exact hasSum_empty
  -- the sum over the cubes
  have htot := hasSum_sum (s := Finset.univ) fun q _ => hq q
  have hind : HasSum (fun j : {ι : ∀ i, I i // LinkedT ω ι} =>
      if (∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)) then
        chainComp n E (restA Rst (Yq (g (j.1 i₀)))) (fun i => K i (j.1 i) Φ) f else 0)
      (∑ q, chainComp n E (restA Rst (Yq q)) (Kop q) f) := by
    refine HasSum.congr_fun htot fun j => ?_
    by_cases hd : ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)
    · rw [if_pos hd, Finset.sum_eq_single (g (j.1 i₀))]
      · rw [if_pos ⟨hd, rfl⟩]
      · intro q _ hq
        rw [if_neg fun h => hq h.2.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hd]
      exact (Finset.sum_eq_zero fun q _ => if_neg fun h => hd h.1).symm
  have hs := (hasSum_subtype_iff_indicator (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
    ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)})
    (f := fun j => chainComp n E (restA Rst (Yq (g (j.1 i₀)))) (fun i => K i (j.1 i) Φ) f)).2 (by
      refine HasSum.congr_fun hind fun j => ?_
      by_cases hd : ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)
      · rw [Set.indicator_of_mem (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
          ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)}) hd, if_pos hd]
      · rw [Set.indicator_of_notMem (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
          ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)}) hd, if_neg hd])
  rw [ContinuousLinearMap.sum_apply]
  exact hs

end WalkFamilies
end CoreLean

end
