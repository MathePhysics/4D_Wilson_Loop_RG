module

public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # The statement of `lem:walk-calculus` with the hypotheses of its proof

BALABAN_CORE.tex, l. 9833–9849. `WalkCalculusStatement`(ii) (`WalkLemmaStatements.lean`) omits five properties which
the core's setting has and its proof (l. 9848–9853) uses:
* (a) the block norms of the kinds are block norms (`IsBlockNorm`: `[f]_y ≥ 0`, homogeneity, and `‖f‖ ≤ CΣ_y[f]_y`):
  the sums of (W1) are monotone in the block norms only for nonnegative block norms, and a product whose block norms
  vanish is `0` only through the domination (the unlinked products, and the convergence of (W4));
* (b) the restrictions `1_Y` commute with the restrictions to sets of sites: the product reads its input on its last
  cube (W1) through `1_{Y_n}`;
* (c) the restrictions commute with the adjoint action of gauge transformations (core, the remark after
  `def:unit-walks`, l. 10667: "commutes with the adjoint action of gauge transformations"), which (W2) of the
  products uses;
* (d) the separation `27(20 + 2R_W)L ≤ R` of `def:parameter-operators`(i), through which at most `N''` keys of
  linked walks meet a cube (`card_linkKeys_le`), which (W3) uses;
* (e) the spaces of the objects are finite-dimensional (the objects on the finite lattice), for the convergence of
  (W4).
`WalkCalculusStatementT` is `WalkCalculusStatement` with (a)–(e) as hypotheses of (ii), and with `[f]_y ≥ 0` for
the inputs in (i): the bound of `HasBlockBound` with `e^{-δd(y, y')}` gives (W1) with `e^{-δd_{(□)}(y, y')} ≥
e^{-δd(y, y')}` only for nonnegative block norms. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)

variable (G : GaugeGroup N)

open Classical in
variable (hD RW) in
/-- **`lem:walk-calculus`** (core l. 9833), `WalkCalculusStatement` with the hypotheses (a)–(e) of its proof in (ii):
the kinds have block norms, the restrictions `1_Y` commute with the restrictions to sets of sites and with the
adjoint action, `27(20 + 2R_W)L ≤ R`, and the spaces are finite-dimensional. -/
def WalkCalculusStatementT {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  -- (i)
  (∀ (r : ℕ), r ≤ RW → ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
      [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
      (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (b : ℝ) (p : ℤ) (δ : ℝ)
      (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂), 0 ≤ b → 0 < δ → (∀ U f y, 0 ≤ κ₁.blk U f y) →
    (∀ q Φ Φ', Φ.EqOn Φ' (enl q (r + 9)) → T q Φ = T q Φ') →
    (∀ q (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl q (r + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => T q (Quad.move U v')) v) →
    (∀ q Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl q (r + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (r + 9)) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f)) →
    (∀ q Φ, Admissible hD RW 𝔔 (enl q (r + 9)) Φ → HasBlockBound κ₁ κ₂ Φ.U (T q Φ) (enl q (r + 4)) b p δ) →
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ 𝔔 b p δ ω (fun _ => b) (fun q => T q.1) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => T q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), T q Φ)) ∧
  -- (ii)
  (27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ Sc : ℝ), 0 < δ → 0 ≤ Sc → (S.toContSeq).r1 (1 / 4) δ ≤ RM →
    4 * Sc * Real.log S.L ≤ δ * RM →
  ∀ {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (Rst : ∀ i, Set Fine → E i →L[ℂ] E i),
    (∀ i X f, Rst i X f = (κ i).rest X f) → (∀ i, (κ i).IsBlockNorm) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (B : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc),
    (∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i)) →
    (∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc) →
  ∀ (Y : (∀ i, I i) → Fin (n + 1) → Option (Set (WalkLocal.Bp S))),
    (∀ ι l, (Y ι l).isSome → (κ l).RestrictsBlocks ∧
      (∀ X X' f, (κ l).rest X ((κ l).rest X' f) = (κ l).rest X' ((κ l).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f, (κ l).rest X ((κ l).act u f) = (κ l).act u ((κ l).rest X f)) →
  let A := fun (ι : ∀ i, I i) (l : Fin (n + 1)) =>
    match Y ι l with
    | none => ContinuousLinearMap.id ℂ (E l)
    | some Ys => Rst l (⋃ y ∈ Ys, (blockOf y : Set Fine))
  let Kc := fun (ι : ∀ i, I i) (Φ : Quad S N) => chainComp n E (A ι) (fun i => K i (ι i) Φ)
  let Linked := fun ι : ∀ i, I i => ∀ i j : Fin n, j.1 = i.1 + 1 → (ω i (ι i)).Linked (ω j (ι j))
  let J := {ι : ∀ i, I i // Linked ι}
  let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
  let numb := fun ι : ∀ i, I i => c ^ (n - 1) * ∏ i, b i (ι i)
  let Bc := (c * countN2 S.L RW) ^ (n - 1) * ∏ i, B i
  (∀ ι Φ, Admissible hD RW 𝔔 (⋃ i, (ω i (ι i)).X) Φ → ¬ Linked ι → Kc ι Φ = 0) ∧
  ∃ ω' : J → RWalk hD RW,
    (∀ ι, (ω' ι).cubes = (List.ofFn fun i => (ω i (ι.1 i)).cubes).flatten) ∧
    IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔 Bc (∑ i, p i) (δ / 2) ω' (fun ι => numb ι.1) (fun ι => Kc ι.1) ∧
    (∀ (i k : Fin (n + 1)) (D : ℝ), i < k → 0 ≤ D →
      (∀ ι : J, ∀ y y', inOpt (Y ι.1 i) y → inOpt (Y ι.1 k) y' → D ≤ S.dF y.1 y'.1) →
      IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔 (Real.exp (-(δ * D / 4)) * Bc) (∑ i, p i) (δ / 4) ω'
        (fun ι => Real.exp (-(δ * D / 4)) * numb ι.1) (fun ι => Kc ι.1)) ∧
    ∀ (Φ : Quad S N) (Kop : ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc), Admissible hD RW 𝔔 Set.univ Φ →
      (∀ i, IsWalkExpansion (K i) Φ (Kop i)) →
      (∀ f, Summable fun ι : J => Kc ι.1 Φ f) ∧
      ((∀ ι ι' l, Y ι l = Y ι' l) → ∀ ι₀ : ∀ i, I i,
        IsWalkExpansion (fun (ι : J) => Kc ι.1) Φ (chainComp n E (A ι₀) Kop)))

end WalkFamilies
end CoreLean

end
