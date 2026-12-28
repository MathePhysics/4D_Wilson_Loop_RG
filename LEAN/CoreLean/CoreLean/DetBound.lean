module

public import CoreLean.DetAnal

@[expose] public section

/-!
# `lem:determinant-polymers`(ii): the bound of `E^d(X)`

* `card_bonds_cell`: a cell of the grid of the side `L^m a_n` contains `(L^m)⁴` points of `T^{(n)}` (`block_ncard`, `L`
  odd), each the first end of at most four bonds of the layer `n`; so at most `4(L^m)⁴` bonds `b` of the layer `n`
  have `k_b = c`;
* `card_sigX`: for a union `X` of cells containing `k_b`, `#σ(X, b) = #(X) - 1`;
* `norm_term_le`: `|l_{b,σ(X,b)}| ≤ Fe^{-(κ₁ - 1)(#(X) - 1)}`, `F = dim 𝔤 e^{16(κ₁+1)}N_𝒟C`, by `eq:parameter-expansion`
  for the function `t ↦ l_b(t1_σ)`, holomorphic and bounded by `F` on the polydisc of the radius `e^{κ₁+1}`
  (`fbS_analyticAt`, `norm_lb_le`);
* `norm_Ed_le`: `|E^d(X)| ≤ C_det #(X)e^{-(κ₁ - 1)#(X)}`, `C_det = 2(L^m + 1)⁴ dim 𝔤 e^{17(κ₁+1)}N_𝒟C`
  (`eq:determinant-term-bound`).
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
include hmn in
/-- **At most `4(L^m)⁴` bonds of the layer `n` have their first ends in a given cell.** -/
lemma card_bonds_cell (Sset : Finset (SequenceIndex.LBond S)) (hSn : ∀ b ∈ Sset, b.1.1 = n) (c : Torus)
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    (Sset.filter fun b => kb m n b = c).card ≤ 4 * (S.L ^ m) ^ 4 := by
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨H, hH⟩ : ∃ H, S.L ^ m = 2 * H + 1 := S.L_odd.pow
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - n) := by have := S.Lpos; positivity
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - n) : ℕ) : ℝ) * sp S.L S.k n := by
    have := RetainedSmallField.ellT_eq_gridSide S (m := 0) (j := n) (by omega)
    simpa [RetainedSmallField.gridSide] using this
  have ha : piSide (S := S) m n = ((2 * H + 1 : ℕ) : ℝ) * sp S.L S.k n := by
    show ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n = _
    rw [hH]
  have hHM : 2 * H + 1 ≤ 2 * S.L ^ (S.mT + S.k - n) := by
    rw [← hH]
    have : S.L ^ m ≤ S.L ^ (S.mT + S.k - n) := Nat.pow_le_pow_right S.Lpos (by omega)
    omega
  have hcard := block_ncard han hM hp ha hHM hc
  set P := Lat (ellT S.L S.mT) (sp S.L S.k n) ∩ cell (piSide (S := S) m n) c
  have hfin : P.Finite := Set.finite_of_ncard_pos (by rw [hcard]; positivity)
  have hmaps : ∀ b ∈ Sset.filter (fun b => kb m n b = c), (b.1.2.1, b.1.2.2) ∈ hfin.toFinset ×ˢ (univ : Finset (Fin 4)) := by
    intro b hb
    obtain ⟨hbS, hbc⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · have := b.2.2.1
      rw [hSn b hbS] at this
      exact this
    · have := (kb_spec m n b).2
      rw [hbc, cm, BlockFormDirichlet.LayerBump.ef_initialFine] at this
      exact this
  have hinj : Set.InjOn (fun b : SequenceIndex.LBond S => (b.1.2.1, b.1.2.2))
      (Sset.filter fun b => kb m n b = c) := by
    intro b hb b' hb' he
    have h1 := hSn b (Finset.mem_filter.1 hb).1
    have h2 := hSn b' (Finset.mem_filter.1 hb').1
    apply Subtype.ext
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (h1.trans h2.symm) (Prod.ext he.1 he.2)
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card P hfin, hcard, ← hH]
  omega

omit [NeZero N] in
/-- **`#σ(X, b) = #(X) - 1`** for a set `X` of cells containing `k_b`. -/
lemma card_sigX {X : Finset Torus} (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) : (sigX hmn X b).card = X.card - 1 := by
  rw [← Finset.card_erase_of_mem hb]
  refine Finset.card_bij (fun c _ => c.1) (fun c hc => ?_) (fun c _ c' _ h => Subtype.ext h) (fun c hc => ?_)
  · have h1 := (Finset.mem_filter.1 hc).2
    have h2 := c.2
    simp only [sig0, Finset.mem_erase] at h2
    exact Finset.mem_erase.2 ⟨h2.1, h1⟩
  · obtain ⟨hne, hcX⟩ := Finset.mem_erase.1 hc
    have hc0 : c ∈ sig0 hmn b := by
      simp only [sig0, Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hne, hX c hcX⟩
    exact ⟨⟨c, hc0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcX⟩, rfl⟩

omit [NeZero N] in
/-- `Y(σ(X, b))` lies in the union of the cells of `X`. -/
lemma Ysig_sub {X : Finset Torus} (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) :
    Ysig hmn b (sigX hmn X b) ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c := by
  rintro y (hy | hy)
  · exact Set.mem_iUnion₂.2 ⟨_, hb, hy⟩
  · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨c.1, (Finset.mem_filter.1 hc).2, hyc⟩

include hG in
/-- **`|l_{b,σ(X,b)}| ≤ Fe^{-(κ₁-1)#σ(X,b)}`** at a quadruple admissible on a set `W` which contains the sets `X(ω₀)`
of the walks with `X⁺(ω₀) ⊆ X` (such as `X⁻`). -/
theorem norm_term_leW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) {X : Finset Torus} (b : SequenceIndex.LBond S)
    (hb : kb m n b ∈ X) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) :
    ‖term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0‖ ≤
      ((Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * (κ₁ + 1)) * countND RW * C)) *
        Real.exp (-(κ₁ - 1) * (sigX hmn X b).card) := by
  have hκp : 0 ≤ κ₁ + 1 := by linarith
  have hlt : Real.exp κ₁ < Real.exp (κ₁ + 1) := Real.exp_lt_exp.2 (by linarith)
  refine (parameter_expansion_open (Finset.univ : Finset (Pb hmn b)).toList (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hκ (fbS hG hmn ω K b (sigX hmn X b) Φ)
    (fun p hp => fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b _ hκp hδM (Ysig_sub hmn b hb) hW hΦ
      (fun i => (hp i).trans hlt))
    (fun p hp => norm_lb_leW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b _ p hκp hδM
      (fun i => ((hp i).trans hlt).le) (Ysig_sub hmn b hb) hW hΦ)).2.1 _

include hG in
/-- **`|l_{b,σ(X,b)}| ≤ Fe^{-(κ₁-1)#σ(X,b)}`** at a quadruple admissible on `X⁻`. -/
theorem norm_term_le (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) {X : Finset Torus} (b : SequenceIndex.LBond S)
    (hb : kb m n b ∈ X) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) Φ) :
    ‖term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0‖ ≤
      ((Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * (κ₁ + 1)) * countND RW * C)) *
        Real.exp (-(κ₁ - 1) * (sigX hmn X b).card) :=
  norm_term_leW hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM b hb (fun _ h => X_sub_Yminus h) hΦ

include hG in
/-- **`eq:determinant-term-bound`**: `|E^d(X)| ≤ C_det#(X)e^{-(κ₁-1)#(X)}`, at a quadruple admissible on a set `W`
which contains the sets `X(ω₀)` of the walks with `X⁺(ω₀) ⊆ X` (such as `X⁻`). -/
theorem norm_Ed_leW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    (hSn : ∀ b ∈ Sset, b.1.1 = n) {X : Finset Torus}
    (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) :
    ‖Ed hG hmn ω K Sset X Φ‖ ≤
      (2 * ((S.L ^ m : ℕ) + 1 : ℝ) ^ 4 * (Module.finrank ℝ (VR hG) : ℝ) * Real.exp (17 * (κ₁ + 1)) *
        countND RW * C) * X.card * Real.exp (-(κ₁ - 1) * X.card) := by
  have hB := majorant_nonneg hK
  set F := (Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * (κ₁ + 1)) * countND RW * C) with hFdef
  have hF0 : 0 ≤ F := by rw [hFdef]; unfold countND; positivity
  set A := F * Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * X.card) with hAdef
  -- each term
  have hterm : ∀ b ∈ Sset.filter (fun b => kb m n b ∈ X),
      ‖term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0‖ ≤ A := by
    intro b hb
    have hbX := (Finset.mem_filter.1 hb).2
    refine (norm_term_leW hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM b hbX hW hΦ).trans (le_of_eq ?_)
    have hpos : 1 ≤ X.card := Finset.card_pos.2 ⟨_, hbX⟩
    have hc : (((X.card - 1 : ℕ)) : ℝ) = (X.card : ℝ) - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [card_sigX hmn hX b hbX, hc, hAdef, hFdef]
    have he : Real.exp (-(κ₁ - 1) * ((X.card : ℝ) - 1)) = Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * X.card) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    ring
  -- the number of the bonds
  have hcount : ((Sset.filter fun b => kb m n b ∈ X).card : ℝ) ≤ 4 * ((S.L ^ m : ℕ) : ℝ) ^ 4 * X.card := by
    have h1 : (Sset.filter fun b => kb m n b ∈ X).card ≤ ∑ c ∈ X, (Sset.filter fun b => kb m n b = c).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun b hb => ?_
        obtain ⟨hbS, hbX⟩ := Finset.mem_filter.1 hb
        exact Finset.mem_biUnion.2 ⟨_, hbX, Finset.mem_filter.2 ⟨hbS, rfl⟩⟩
      · intro c _ c' _ hne
        refine Finset.disjoint_left.2 fun b hb hb' => hne ?_
        exact (Finset.mem_filter.1 hb).2.symm.trans (Finset.mem_filter.1 hb').2
    have h2 : ∑ c ∈ X, (Sset.filter fun b => kb m n b = c).card ≤ ∑ _c ∈ X, 4 * (S.L ^ m) ^ 4 :=
      Finset.sum_le_sum fun c hc => card_bonds_cell hmn Sset hSn c (hX c hc)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := h1.trans h2
    calc ((Sset.filter fun b => kb m n b ∈ X).card : ℝ) ≤ ((X.card * (4 * (S.L ^ m) ^ 4) : ℕ) : ℝ) := by
          exact_mod_cast h3
      _ = 4 * ((S.L ^ m : ℕ) : ℝ) ^ 4 * X.card := by push_cast; ring
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  calc ‖Ed hG hmn ω K Sset X Φ‖
      = 1 / 2 * ‖∑ b ∈ Sset.filter (fun b => kb m n b ∈ X),
          term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0‖ := by
        rw [Ed, norm_mul, norm_neg]; norm_num
    _ ≤ 1 / 2 * ∑ b ∈ Sset.filter (fun b => kb m n b ∈ X), A :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by norm_num)
    _ = 1 / 2 * ((Sset.filter fun b => kb m n b ∈ X).card * A) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 2 * ((4 * ((S.L ^ m : ℕ) : ℝ) ^ 4 * X.card) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hA0) (by norm_num)
    _ ≤ _ := by
        rw [hAdef, hFdef]
        have hL4 : ((S.L ^ m : ℕ) : ℝ) ^ 4 ≤ (((S.L ^ m : ℕ) : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
        have he : Real.exp (16 * (κ₁ + 1)) * Real.exp (κ₁ - 1) ≤ Real.exp (17 * (κ₁ + 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have hN : 0 ≤ countND RW := by unfold countND; positivity
        have hd : (0 : ℝ) ≤ Module.finrank ℝ (VR hG) := Nat.cast_nonneg _
        have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        have hE0 : 0 ≤ Real.exp (-(κ₁ - 1) * X.card) := (Real.exp_pos _).le
        calc 1 / 2 * (4 * ((S.L ^ m : ℕ) : ℝ) ^ 4 * X.card *
              ((Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * (κ₁ + 1)) * countND RW * C) *
                Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * X.card)))
            = 2 * ((S.L ^ m : ℕ) : ℝ) ^ 4 * (Module.finrank ℝ (VR hG) : ℝ) *
                (Real.exp (16 * (κ₁ + 1)) * Real.exp (κ₁ - 1)) * countND RW * C * X.card *
                  Real.exp (-(κ₁ - 1) * X.card) := by ring
          _ ≤ 2 * (((S.L ^ m : ℕ) : ℝ) + 1) ^ 4 * (Module.finrank ℝ (VR hG) : ℝ) *
                Real.exp (17 * (κ₁ + 1)) * countND RW * C * X.card * Real.exp (-(κ₁ - 1) * X.card) := by
              gcongr

include hG in
/-- **`eq:determinant-term-bound`**: `|E^d(X)| ≤ C_det#(X)e^{-(κ₁-1)#(X)}`, at a quadruple admissible on `X⁻`. -/
theorem norm_Ed_le (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    (hSn : ∀ b ∈ Sset, b.1.1 = n) {X : Finset Torus}
    (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) Φ) :
    ‖Ed hG hmn ω K Sset X Φ‖ ≤
      (2 * ((S.L ^ m : ℕ) + 1 : ℝ) ^ 4 * (Module.finrank ℝ (VR hG) : ℝ) * Real.exp (17 * (κ₁ + 1)) *
        countND RW * C) * X.card * Real.exp (-(κ₁ - 1) * X.card) :=
  norm_Ed_leW hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset hSn hX (fun _ h => X_sub_Yminus h) hΦ

end WalkFamilies

end CoreLean
