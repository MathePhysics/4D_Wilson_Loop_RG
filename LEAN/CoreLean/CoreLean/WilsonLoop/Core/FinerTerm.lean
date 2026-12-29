module

public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.RangedFieldBounds
public import CoreLean.WilsonLoop.Core.CauchyPot
public import CoreLean.WilsonLoop.Core.FinerSum
public import CoreLean.WilsonLoop.Core.FinerCubes
public import CoreLean.WilsonLoop.Core.FinerField

@[expose] public section

/-!
# The terms of finer scales on a domain of the interior

`prop:r-potentials` (Core, `BALABAN_CORE.tex`), "The constituents" and "The bound of a constituent": a term `f` of the
scale `j ≤ n` with the domain `X^{∼3}`, `X` a connected union of cubes of `π_j`, as a function of the field `𝐀` of the
configuration `e^{ia₀𝐀}U` at the background `U`.

* `FinerIdx.natural`, `FinerIdx.dom`: the cubes of `π_n` which contain a cube of `X^{∼3}`, and the set of `X^{∼3}`.
* `ReadsOn`: a function of the pairs which reads the pair on a domain.
* `finerCauchyTerm`: the term with its cubes, as a `CauchyTerm`.
* `FinerTerm`: the hypotheses on a term.
* `FinerTerm.norm_constituent_le`: the bound of a constituent.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {hn : n ≤ S.k}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The cubes of a term -/

/-- The cubes of `π_n` which contain a cube of `X^{∼3}`. -/
def FinerIdx.natural (i : FinerIdx hn) : Finset (scaleGrid S n).Idx :=
  CubeGrid.cover (FinerIdx.grid hn i.1) (stepGrid S hn) (Cubes.enlargeIter 3 i.2)

/-- The set `X^{∼3}`. -/
def FinerIdx.dom (i : FinerIdx hn) : Set (Tor (ellT S.L S.mT)) := gset S i.1 (Cubes.enlargeIter 3 i.2)

theorem FinerIdx.mem_dom_iff (i : FinerIdx hn) {x : Site (SequenceAverages.N0 S)} :
    x ∈ RetainedSmallField.fineSet S i.dom ↔ (FinerIdx.grid hn i.1).cubeOf x ∈ Cubes.enlargeIter 3 i.2 :=
  ef_mem_gset_iff ((Nat.lt_succ_iff.1 i.1.2).trans hn)

/-- The sites of `X^{∼3}` lie in the cubes of `π_n` which contain a cube of `X^{∼3}`. -/
theorem FinerIdx.dom_subset (i : FinerIdx hn) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ RetainedSmallField.fineSet S i.dom) : S.ef x ∈ gset S n i.natural :=
  (ef_mem_gset_iff hn).2 (CubeGrid.mem_cover.2 ⟨_, i.mem_dom_iff.1 hx, CubeGrid.parent_cubeOf (side_dvd i.1) x⟩)

theorem FinerIdx.hat_subset (i : FinerIdx hn) : i.hat ⊆ i.natural :=
  CubeGrid.cover_mono (Cubes.subset_enlargeIter 3 i.2)

/-- **Every cube of `X^{♮}` is joined to `X̂` by a chain of at most `13` cubes.** -/
theorem FinerIdx.link (i : FinerIdx hn) : ∀ q ∈ i.natural, ∃ W ⊆ i.natural, Cubes.IsConn W ∧ q ∈ W ∧ (W ∩ i.hat).Nonempty ∧
    #W ≤ 13 := fun q hq => by
  obtain ⟨c', hc', hq'⟩ := CubeGrid.mem_cover.1 hq
  obtain ⟨c, hc, hcc⟩ := Cubes.mem_enlargeIter.1 hc'
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_chain_of_near hcc
  refine ⟨CubeGrid.cover (FinerIdx.grid hn i.1) (stepGrid S hn) W,
    CubeGrid.cover_mono fun a ha => Cubes.mem_enlargeIter.2 ⟨c, hc, h5 a ha⟩, CubeGrid.IsConn.cover (side_dvd i.1) h1,
    CubeGrid.mem_cover.2 ⟨c', h3, hq'⟩, ⟨_, mem_inter.2 ⟨CubeGrid.mem_cover.2 ⟨c, h2, rfl⟩,
      CubeGrid.mem_cover.2 ⟨c, hc, rfl⟩⟩⟩, card_image_le.trans h4⟩

/-- `#X ≤ 2⁹ e^{d_j(X)}`, in the form of the bounds below. -/
theorem FinerIdx.card_enlarge_le (i : FinerIdx hn) (hi : Cubes.IsConn i.2) :
    (#(Cubes.enlargeIter 3 i.2) : ℝ) ≤ 2 ^ 21 * (1 + i.size) := by
  have h1 : (#(Cubes.enlargeIter 3 i.2) : ℝ) ≤ (2 * (3 + 1)) ^ 4 * #i.2 := by exact_mod_cast card_enlargeIter_le 3 i.2
  have h2 := CubeGrid.card_le_two_pow_nine_mul (FinerIdx.grid hn i.1) hi
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq ?_)
  show _ = 2 ^ 21 * (1 + (FinerIdx.grid hn i.1).linSize i.2)
  ring

/-- **The number of the constituents of a term.** -/
theorem FinerIdx.card_active_le (i : FinerIdx hn) (hi : Cubes.IsConn i.2) :
    (#(stepActive S n i.natural) : ℝ) ≤ 2 ^ 29 * Real.exp i.size := by
  have h1 : (#(stepActive S n i.natural) : ℝ) ≤ 4 ^ 4 * #i.natural := by exact_mod_cast card_stepActive_le hn i.natural
  have h2 : (#i.natural : ℝ) ≤ #(Cubes.enlargeIter 3 i.2) := by exact_mod_cast card_image_le
  have h3 := Real.add_one_le_exp i.size
  have h4 := (h2.trans (i.card_enlarge_le hi)).trans (mul_le_mul_of_nonneg_left (by linarith only [h3]) (by norm_num) :
    _ ≤ 2 ^ 21 * Real.exp i.size)
  linarith only [h1, h4]

/-! ### The functions of the terms -/

/-- `f` reads the configuration at the bonds of `X` and the current at its interior bonds. -/
def ReadsOn (X : Set (Tor (ellT S.L S.mT)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) : Prop :=
  ∀ q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ, q.1 μ x = q'.1 μ x) →
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → q.2 μ x = q'.2 μ x) → f q = f q'

omit [NeZero N] in
theorem expMul_congr {U : Config N (SequenceAverages.N0 S)} {H H' : Form1 N (SequenceAverages.N0 S)} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : H μ x = H' μ x) : expMul (aC S) H U μ x = expMul (aC S) H' U μ x := by
  show expU ((Complex.I * aC S) • H μ x) * U μ x = expU ((Complex.I * aC S) • H' μ x) * U μ x
  rw [h]

/-- The function of the field reads it at the bonds whose first end lies in `X`. -/
theorem ReadsOn.moveFn {X : Set (Tor (ellT S.L S.mT))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hf : ReadsOn X f)
    (U : Config N (SequenceAverages.N0 S)) {H H' : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ μ, ∀ x ∈ RetainedSmallField.fineSet S X, H μ x = H' μ x) : moveFn hG U f H = moveFn hG U f H' := by
  have h1 : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ,
      expMul (aC S) (projF hG S H) U μ x = expMul (aC S) (projF hG S H') U μ x := fun μ x hx =>
    expMul_congr (by rw [projF_apply, projF_apply, h μ x hx.1])
  exact hf _ _ h1 fun μ x hx => current_congr_interior hG h1 hx

/-- The cubes of `π_n` with a site at which the function of a cube of the step does not vanish. -/
def stepSupp (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (StepCubes.stepQ S n)) : Finset (scaleGrid S n).Idx :=
  univ.filter fun c => ∃ x, S.ef x ∈ gset S n {c} ∧ StepCubes.stepZeta S n k x ≠ 0

theorem mem_stepSupp (hn : n ≤ S.k) (k : Fin 4 → Fin (StepCubes.stepQ S n)) (x : Site (SequenceAverages.N0 S))
    (hx : StepCubes.stepZeta S n k x ≠ 0) : S.ef x ∈ gset S n (stepSupp S n k) := by
  refine (ef_mem_gset_iff hn).2 (mem_filter.2 ⟨mem_univ _, x, ?_, hx⟩)
  exact (ef_mem_gset_iff hn).2 (mem_singleton_self _)

/-- **A term of a finer scale** with its cubes, for `prop:cauchy-potentials`(iv). -/
def finerCauchyTerm (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (i : FinerIdx hn) (hi : Cubes.IsConn i.2)
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (hf : ReadsOn i.dom f) :
    CauchyTerm N S n (Fin 4 → Fin (StepCubes.stepQ S n)) (StepCubes.stepZeta S n) (stepSupp S n) where
  X := i.hat
  Yn := i.natural
  Φ := moveFn hG U f
  𝒢 := stepActive S n i.natural
  isConn := CubeGrid.IsConn.cover (side_dvd i.1) hi
  subset := i.hat_subset
  link := i.link
  reads _ _ h := hf.moveFn U fun μ x hx => h μ x (i.dom_subset hx)
  sum_eq _ hx := sum_stepActive hn i.natural hx

/-! ### The hypotheses on a term and the bound of its constituents -/

/-- The numbers of the move: `t_A` and `t_J` of the background, `t_*` of the discs, `T`, and `Λ` of the radii. -/
structure MoveNums where
  tA : ℝ
  tJ : ℝ
  ts : ℝ
  T : ℝ
  Λ : ℝ

structure MoveNums.Good (m : MoveNums) : Prop where
  T_pos : 0 < m.T
  T_le : m.T ≤ 1
  tA_le : m.tA ≤ m.T
  tJ_le : m.tJ ≤ m.T
  ts_le : 2 * m.ts ≤ m.T
  Λ_pos : 0 < m.Λ

/-- **The hypotheses of `prop:r-potentials` on a term** `(j, X)` with the function `f` on the pairs, at the background
`U`: (a) the domain lies in the layer `n` of the old sequence; (b) on the `2⁴` cubes of `π_n` about a corner which meet
the domain there is a gauge in which `U = e^{ia₀A}` with `a_n‖A‖, a_n²‖∇A‖ ≤ t_A`, and the current of `U` is at most `t_J`
on the domain; (c) `f` is holomorphic and bounded by `ϱ` at the pairs of the fields with numbers less than `t_*`, the pairs of the real
fields among them lying in the set `𝔇`; at the scales `j < n` it has the properties of `prop:finer-second-order`; and it
takes the same value at two pairs of `𝔇` which are transforms of each other by a gauge transformation with values in
`G`, one of them being real. -/
structure FinerTerm (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (m : MoveNums) (i : FinerIdx hn)
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (ϱ : ℝ) : Prop where
  isConn : Cubes.IsConn i.2
  one_le : 1 ≤ (i.1 : ℕ)
  reads : ReadsOn i.dom f
  interior : ∀ x ∈ RetainedSmallField.fineSet S i.dom, S.ef x ∈ S.Ω n
  holo : FieldFam hG S i.dom n β U m.ts 𝔇 f ϱ
  triv : (i.1 : ℕ) < n → ∃ w : QWeights, w.Le N m.Λ ∧ TrivTerm hG i.dom i.1 β w 𝔇 f ϱ
  inv : ∀ q ∈ 𝔇, ∀ q' ∈ 𝔇, IsRealPair G q → ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    (∀ x, u x ∈ G.carrier) →
      (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S i.dom) μ, q'.1 μ x = q.1.gauge u μ x) →
        (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) → f q' = f q
  gauge : (i.1 : ℕ) < n → ∀ q : (stepGrid S hn).Idx,
    (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q) →
      ∃ v A, GaugeOn G S (gset S n (octant q)) n m.tA U v A
  current : (i.1 : ℕ) < n → ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ x →
    sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ m.tJ

omit [NeZero N] in
theorem GaugeOn.mono {X X' : Set (Tor (ellT S.L S.mT))}
    (hX : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S X') {tA : ℝ}
    {U : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 S)} (h : GaugeOn G S X' n tA U v A) : GaugeOn G S X n tA U v A where
  hU := h.hU
  hv := h.hv
  hA := h.hA
  eq μ x hx := h.eq μ x ⟨hX hx.1, hX hx.2⟩
  sup μ x hx := h.sup μ x ⟨hX hx.1, hX hx.2⟩
  grad μ ν x hx := h.grad μ ν x ⟨hX hx.1, hX hx.2.1, hX hx.2.2.1, hX hx.2.2.2⟩
  nonneg := h.nonneg
  small := h.small

/-- The side `M` in the constants. -/
theorem one_le_M (S : SeqDom) : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)

/-- `λ = 2²² M`. -/
def finerLam (S : SeqDom) : ℝ := 2 ^ 22 * (S.L : ℝ) ^ S.mM

theorem finerLam_pos (S : SeqDom) : 0 < finerLam S := mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_M S))

/-- **The box of a domain and its gauge.** A domain which is small against the cubes of `π_n` lies in the `2⁴` cubes about a corner; it
has a base point with coordinates, and the gauge of those cubes. -/
theorem FinerIdx.exists_box (i : FinerIdx hn) (hi : Cubes.IsConn i.2) (h1i : 1 ≤ (i.1 : ℕ)) (hL : 3 ≤ S.L) (hjn : (i.1 : ℕ) < n)
    (hc₃ : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (n - i.1)) {tA : ℝ}
    {U : Config N (SequenceAverages.N0 S)}
    (hgauge : ∀ q : (stepGrid S hn).Idx, (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q) →
      ∃ v A, GaugeOn G S (gset S n (octant q)) n tA U v A) :
    ∃ (δ : ℝ) (x₀ : Site (SequenceAverages.N0 S)) (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ)
      (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N (SequenceAverages.N0 S)),
      0 ≤ δ ∧ δ ≤ finerLam S * (1 + i.size) ∧ BoxGeom S i.dom i.1 δ x₀ crd ∧ GaugeOn G S i.dom n tA U v A₀ := by
  have hjk : (i.1 : ℕ) ≤ S.k := hjn.le.trans hn
  set g := stepGrid S hjk with hg
  set X3 : Finset g.Idx := Cubes.enlargeIter 3 i.2 with hX3
  have hX3c : Cubes.IsConn X3 := hi.enlargeIter 3
  have hs : 3 ≤ g.side := hL.trans (Nat.le_self_pow (by omega) S.L)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM := one_le_M S
  have hM0 := zero_lt_one.trans_le hM
  have hd := i.size_nonneg
  -- the number `δ_Z`
  set δ : ℝ := (S.L : ℝ) ^ S.mM * (#X3 + 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδle : δ ≤ finerLam S * (1 + i.size) := by
    have h1 := i.card_enlarge_le hi
    have h2 : (#X3 : ℝ) + 2 ≤ 2 ^ 22 * (1 + i.size) := by linarith only [h1, hd]
    refine (mul_le_mul_of_nonneg_left h2 hM0.le).trans_eq ?_
    rw [finerLam]; ring
  -- the domain against the cubes of `π_n`
  have hside : 2 * (g.side * (#X3 + 2)) ≤ (stepGrid S hn).side := by
    have h1 : (2 : ℝ) * (((g.side : ℕ) : ℝ) * (#X3 + 2)) ≤ (((stepGrid S hn).side : ℕ) : ℝ) := by
      have e1 : ((g.side : ℕ) : ℝ) = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (i.1 : ℕ) := side_eq hjk
      rw [e1, side_eq hn]
      have h2 := hδle.trans hc₃
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hL0 (i.1 : ℕ)).le
      have h4 : (S.L : ℝ) ^ (n - i.1) * (S.L : ℝ) ^ (i.1 : ℕ) = (S.L : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hjn.le]
      rw [mul_assoc ((S.L : ℝ) ^ S.mM / 2), h4] at h3
      rw [hδ] at h3
      linarith only [h3]
    exact_mod_cast h1
  have hN0 : (stepGrid S hn).side < SequenceAverages.N0 S := by
    have h1 := (stepGrid S hn).side_mul_num
    have h2 : 2 ≤ (stepGrid S hn).num := by
      show 2 ≤ 2 * S.L ^ (S.mT + S.k - (S.mM + n))
      have := Nat.one_le_pow (S.mT + S.k - (S.mM + n)) S.L S.Lpos
      omega
    have h3 := (stepGrid S hn).side_pos
    calc (stepGrid S hn).side < (stepGrid S hn).side * 2 := by omega
      _ ≤ (stepGrid S hn).side * (stepGrid S hn).num := Nat.mul_le_mul_left _ h2
      _ = _ := h1
  obtain ⟨c₀, hc₀⟩ := hX3c.nonempty
  have hbox : BoxGeom S i.dom i.1 δ (cubeBase hjk c₀) (crdAt (cubeBase hjk c₀)) :=
    boxGeom_gset hjk hs hX3c hc₀ (hside.trans_lt hN0)
  -- the gauge on the cubes about a corner
  have hD : 2 * (g.side * (#X3 + 1) + 1) ≤ (stepGrid S hn).side := by
    refine le_trans (Nat.mul_le_mul_left 2 ?_) hside
    rw [mul_add, mul_add]; omega
  obtain ⟨q, hq⟩ := exists_octant (stepGrid S hn) hD (cubeBase hjk c₀)
  have hsub : ∀ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q := fun x hx =>
    hq x (d1_centre_le hs hX3c hc₀ (i.mem_dom_iff.1 hx))
  have hbase : cubeBase hjk c₀ ∈ RetainedSmallField.fineSet S i.dom := (hbox.base 0).1
  obtain ⟨v, A₀, hv⟩ := hgauge q ⟨_, hbase, hsub _ hbase⟩
  have hv' : GaugeOn G S i.dom n tA U v A₀ := hv.mono (X' := gset S n (octant q)) fun x hx =>
    show S.ef x ∈ gset S n (octant q) from (ef_mem_gset_iff hn).2 (hsub x hx)
  exact ⟨δ, _, _, v, A₀, hδ0, hδle, hbox, hv'⟩

namespace FinerTerm

variable {U : Config N (SequenceAverages.N0 S)} {β : ℝ} {m : MoveNums} {i : FinerIdx hn}
  {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}

/-- **The change of the term along the fields with numbers less than `t_*`**, at a scale `j < n`, if the domain is small
against the cubes of `π_n`. -/
theorem norm_sub_le (h : FinerTerm hG U β m i 𝔇 f ϱ) (hsimple : G.IsSimple) (hL : 3 ≤ S.L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : m.Good) (hjn : (i.1 : ℕ) < n)
    (hc₁ : finerLam S * (1 + i.size) * (m.T / (S.L : ℝ) ^ (n - i.1)) ≤ 1 / 4096)
    (hc₂ : 2 * m.Λ * (finerLam S * (1 + i.size)) * (m.T / ((S.L : ℝ) ^ (n - i.1)) ^ 2) ≤ 1 / 4)
    (hc₃ : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (n - i.1))
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC) {h' : ℝ} (hh : h' < m.ts)
    (hAb : FieldBounds S i.dom n U β h' A) :
    ‖f (movePair hG U A) - f (1, 0)‖ ≤
      32 * ϱ * (m.Λ * (finerLam S * (1 + i.size)) * m.T) ^ 2 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 := by
  have hF := h.holo
  obtain ⟨w, hw, hf⟩ := h.triv hjn
  obtain ⟨δ, x₀, crd, v, A₀, hδ0, hδle, hbox, hv'⟩ := i.exists_box h.isConn h.one_le hL hjn hc₃ (h.gauge hjn)
  have hd := i.size_nonneg
  have hT0 := hm.T_pos
  have hcond : FinerCond S i.1 n δ m.Λ m.T := by
    refine ⟨hT0, hm.T_le, le_trans ?_ hc₁, le_trans ?_ hc₂⟩
    · exact mul_le_mul_of_nonneg_right hδle (by positivity)
    · have hΛ := hm.Λ_pos
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle (by positivity)) (by positivity)
  have h5 := hF.norm_sub_le hsimple hjn.le hn hβ0 hβ1 hw hf hbox hv' (h.current hjn) hm.tA_le hm.tJ_le hm.ts_le hcond hA
    hh hAb
  refine h5.trans ?_
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans (hF.bound A hA h' hh hAb)
  have hΛ := hm.Λ_pos
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity))
    (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle hΛ.le) hT0.le

/-- **The bound of a constituent** (`prop:r-potentials`): for a form `H` with numbers at most `η < t_*` and a function
`ζ` with the bounds of a function of a cube of the step. -/
theorem norm_constituent_le (h : FinerTerm hG U β m i 𝔇 f ϱ) (hsimple : G.IsSimple) (hL : 3 ≤ S.L) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hUc : ∀ μ x, U μ x ∈ G.carrier) (hm : m.Good) {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ ν x, H ν x ∈ G.lieC) {η c : ℝ} (hη : 0 < η) (hηs : η < m.ts) (hc0 : 0 ≤ c)
    (hHb : FieldBounds S i.dom n U β η H) {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S i.dom n c ζ) :
    ‖cauchyConstituent (moveFn hG U f) ζ H‖ ≤ (1 + 3 * c) * η / (m.ts - η) * (ϱ *
      ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)))) := by
  have hF := h.holo
  set r := (m.ts - η) / ((1 + 3 * c) * η) with hr
  have hr0 : 0 < r := div_pos (sub_pos.2 hηs) (by positivity)
  have hrinv : (1 + 3 * c) * η / (m.ts - η) = r⁻¹ := by rw [hr, inv_div]
  have hd := i.size_nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK := finerConst_nonneg (Λ := m.Λ) (lam := finerLam S) (T := m.T) (c := (S.L : ℝ) ^ S.mM / 2)
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans (hF.bound H hH η hηs hHb)
  -- the estimate of Cauchy alone
  have h1 : ‖cauchyConstituent (moveFn hG U f) ζ H‖ ≤ ϱ / r :=
    hF.norm_cauchyConstituent_le_of hn hUc hβ1 hη hηs hc0 hH hHb hζ 0 fun A hA h' hh hAb => by
      rw [sub_zero]; exact hF.bound A hA h' hh hAb
  rw [hrinv, inv_mul_eq_div, le_div_iff₀ hr0]
  rw [le_div_iff₀ hr0] at h1
  rcases (Nat.lt_succ_iff.1 i.1.2).lt_or_eq with hjn | hjn
  · -- the scales below `n`
    have ht : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - i.1) := one_le_pow₀ hL1
    have h2 := le_of_finer_conditions (b := ‖cauchyConstituent (moveFn hG U f) ζ H‖ * r) (e := ϱ) (T := m.T)
      (c := (S.L : ℝ) ^ S.mM / 2) hm.Λ_pos.le (finerLam_pos S).le hm.T_pos.le
      (half_pos (zero_lt_one.trans_le (one_le_M S))) hd ht hϱ (by linarith only [h1, hϱ]) fun k1 k2 k3 => by
        have h3 := hF.norm_cauchyConstituent_le_of hn hUc hβ1 hη hηs hc0 hH hHb hζ (f (1, 0)) fun A hA h' hh hAb =>
          h.norm_sub_le hsimple hL hβ0 hβ1 hm hjn k1 k2 k3 hA hh hAb
        exact (le_div_iff₀ hr0).1 h3
    refine h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hϱ)
    linarith only
  · -- the scale `n`
    refine h1.trans (le_mul_of_one_le_right hϱ ?_)
    have h3 : (S.L : ℝ) ^ (n - i.1) = 1 := by rw [hjn, Nat.sub_self, pow_zero]
    rw [h3, one_pow, div_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hd])) (by linarith only [hK])

end FinerTerm

end CoreLean.WilsonLoop

end
