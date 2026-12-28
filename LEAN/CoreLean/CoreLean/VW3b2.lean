module

public import CoreLean.VW1a
public import CoreLean.VW3b1

@[expose] public section

/-! # `lem:vertex-walks`, terms of one cube: the second entry and the commutators

BALABAN_CORE.tex, proof of `lem:vertex-walks`, the local domains and terms (c), (d) (l. 10181–10187). At a quadruple
with `vxSize < γ` the parts of the second entry on `□̃⁹` are at most `γa_j^{-2}`, `γa_j^{-2}`, `γa_j^{-3}`, and the Hölder
quotients of `K` and `ψ` at scale `j` along the shortest paths in `□̃⁹` at most `γa_j^{-2}` (`vx_sup_K`, `vx_sup_psi`,
`vx_sup_p`, `vx_hold_K`, `vx_hold_psi`). "A commutator is at most twice the product of the norms, and its modulus at most
twice the modulus of `K` or `ψ` times the supremum of `h_□²λ` plus twice the supremum of `K` or `ψ` times the modulus of
`h_□²λ`" (`brk_parts`): `Ad_{𝐔(γ)}[X', g'] - [X, g] = [Ad X' - X, Ad g'] + [X, Ad g' - g]`. The modulus of a field along
one pair of sites of `Δ̃(y)` is bounded by its bond differences (`pair_of_bonds`, the pairwise form of `holder_of_bonds`).
* `vx_sup_K`, `vx_sup_psi`, `vx_sup_p`, `vx_hold_K`, `vx_hold_psi`, `pair_of_bonds`, `Ad_brk`, `brk_parts`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal Transports SmallFieldBlocks SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Entry

variable (q : Cube S hM hR) (β : ℝ) (Φ : Quad S N)

lemma supIn_nonneg {ι : Type*} (f : ι → Fine → Mat) (P : ι → Fine → Prop) : 0 ≤ supIn f P :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _

lemma holdIn_nonneg {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (f : ι → Fine → Mat)
    (P : ι → Fine → Prop) (X : Set Fine) : 0 ≤ holdIn j U β f P X :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

lemma le_supIn {ι : Type*} [Finite ι] (f : ι → Fine → Mat) (P : ι → Fine → Prop) {i : ι} {x : Fine} (h : P i x) :
    ‖f i x‖ ≤ supIn f P :=
  le_csSup ((supIn_idx_finite P).image _).bddAbove ⟨(i, x), h, rfl⟩

lemma le_holdIn {ι : Type*} [Finite ι] (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (f : ι → Fine → Mat)
    (P : ι → Fine → Prop) (X : Set Fine) {a : ι × Fine × Fine × List (Bond (SequenceAverages.N0 S))}
    (h : a ∈ holdIdx j P X) : holdTerm j U β f a ≤ holdIn j U β f P X :=
  le_csSup ((holdIdx_finite j P X).image _).bddAbove ⟨a, h, rfl⟩

variable {q β Φ} {γ : ℝ}

lemma vx_parts (h : vxSize q β Φ < γ) :
    sp S.L S.k q.1 ^ 2 * supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) < γ ∧
    sp S.L S.k q.1 ^ 2 * holdIn q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9) < γ ∧
    sp S.L S.k q.1 ^ 2 * supIn (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) < γ ∧
    sp S.L S.k q.1 ^ 2 * holdIn q.1 Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9) < γ ∧
    sp S.L S.k q.1 ^ 3 * supIn Φ.p (bondIn (enl q 9)) < γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have h1 := supIn_nonneg (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9))
  have h2 := holdIn_nonneg β q.1 Φ.U (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)
  have h3 := supIn_nonneg (fun _ : Unit => Φ.ψ) (siteIn (enl q 9))
  have h4 := holdIn_nonneg β q.1 Φ.U (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9)
  have h5 := supIn_nonneg Φ.p (bondIn (enl q 9))
  have p2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  have p3 : 0 < sp S.L S.k q.1 ^ 3 := by positivity
  unfold vxSize at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg p2.le h1, mul_nonneg p2.le h2, mul_nonneg p2.le h3,
    mul_nonneg p2.le h4, mul_nonneg p3.le h5]

/-- `‖K_{μν}(x)‖ ≤ γa_j^{-2}` on the plaquettes of `□̃⁹`. -/
lemma vx_sup_K (h : vxSize q β Φ < γ) {μ ν : Fin 4} {x : Fine} (hx : plaqIn (enl q 9) (μ, ν) x) :
    sp S.L S.k q.1 ^ 2 * ‖Φ.K μ ν x‖ ≤ γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have := le_supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (i := (μ, ν)) hx
  nlinarith [(vx_parts h).1, sq_nonneg (sp S.L S.k q.1)]

/-- `‖ψ(x)‖ ≤ γa_j^{-2}` on `□̃⁹`. -/
lemma vx_sup_psi (h : vxSize q β Φ < γ) {x : Fine} (hx : x ∈ enl q 9) :
    sp S.L S.k q.1 ^ 2 * ‖Φ.ψ x‖ ≤ γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have := le_supIn (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (i := ()) hx
  nlinarith [(vx_parts h).2.2.1, sq_nonneg (sp S.L S.k q.1)]

/-- `‖p_μ(x)‖ ≤ γa_j^{-3}` on the bonds of `□̃⁹`. -/
lemma vx_sup_p (h : vxSize q β Φ < γ) {μ : Fin 4} {x : Fine} (hx : bondIn (enl q 9) μ x) :
    sp S.L S.k q.1 ^ 3 * ‖Φ.p μ x‖ ≤ γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have := le_supIn Φ.p (bondIn (enl q 9)) (i := μ) hx
  have p3 : 0 < sp S.L S.k q.1 ^ 3 := by positivity
  nlinarith [(vx_parts h).2.2.2.2]

/-- The Hölder quotient of `K` at scale `j` along a shortest path in `□̃⁹`. -/
lemma vx_hold_K (h : vxSize q β Φ < γ) {μ ν : Fin 4} {x x' : Fine} {π : List (Bond (SequenceAverages.N0 S))}
    (hx : plaqIn (enl q 9) (μ, ν) x) (hx' : plaqIn (enl q 9) (μ, ν) x') (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ)) (hπ : IsShortest x x' π) (hpath : pathIn (enl q 9) π) :
    sp S.L S.k q.1 ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) *
      ‖Ad (Φ.U.hol π) (Φ.K μ ν x') - Φ.K μ ν x‖) ≤ γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have := le_holdIn β q.1 Φ.U (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)
    (a := ((μ, ν), x, x', π)) ⟨hx, hx', hne, hd, hπ, hpath⟩
  have p2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  have h2 := (vx_parts h).2.1
  calc _ = sp S.L S.k q.1 ^ 2 * holdTerm q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) ((μ, ν), x, x', π) := rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left this p2.le
    _ ≤ γ := h2.le

/-- The Hölder quotient of `ψ` at scale `j` along a shortest path in `□̃⁹`. -/
lemma vx_hold_psi (h : vxSize q β Φ < γ) {x x' : Fine} {π : List (Bond (SequenceAverages.N0 S))}
    (hx : x ∈ enl q 9) (hx' : x' ∈ enl q 9) (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ))
    (hπ : IsShortest x x' π) (hpath : pathIn (enl q 9) π) :
    sp S.L S.k q.1 ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) *
      ‖Ad (Φ.U.hol π) (Φ.ψ x') - Φ.ψ x‖) ≤ γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have := le_holdIn β q.1 Φ.U (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9)
    (a := ((), x, x', π)) ⟨hx, hx', hne, hd, hπ, hpath⟩
  have p2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  have h2 := (vx_parts h).2.2.2.1
  calc _ = sp S.L S.k q.1 ^ 2 * holdTerm q.1 Φ.U β (fun _ : Unit => Φ.ψ) ((), x, x', π) := rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left this p2.le
    _ ≤ γ := h2.le

end Entry

/-- **The modulus of a field along one pair of sites of `Δ̃(y)`** from its bond differences. -/
theorem pair_of_bonds (hLT : 10 < S.L ^ S.mT) {U : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hV : VectorBlockTransports S U y 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (g : Fine → Mat) {M : ℝ}
    (hb : ∀ b : Bond (SequenceAverages.N0 S), Blocks.dinf b.site y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf b.plus y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖bondDiff U g b‖ ≤ SequenceAverages.a0 S * M)
    {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hx : x ∈ blockTilde y) (hx' : x' ∈ blockTilde y)
    (hne : x ≠ x') (hγ : IsShortest x x' γ) :
    ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (g x') - g x‖ ≤
      2 ^ 11 * (SequenceAverages.a0 S * aB S y) * M := by
  have ha0 := SequenceAverages.a0_pos S
  have haB := aB_pos S y
  change Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 at hx
  change Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 at hx'
  have hd1 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  set r := (Blocks.d1 x x' : ℝ) / aB S y with hr
  have hr0 : 0 < r := div_pos hd1 haB
  have hr8 : r ≤ 8 := by
    rw [hr, div_le_iff₀ haB]
    have h4 := d1_le_four_dinf' x x'
    have ht := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at ht
    have : Blocks.d1 x x' ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by omega
    have : (Blocks.d1 x x' : ℝ) ≤ 8 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast this
    exact this
  have hpath := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx hx'
  have htel := telescope_le U g γ x 1 hγ.1 (fun π hπ Z => by
    rw [Ad_one]
    exact prefix_transport hLT y hV hx hx' hγ π hπ Z)
  rw [Ad_one, hγ.2.1] at htel
  have hM : 0 ≤ SequenceAverages.a0 S * M := by
    have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
    rcases γ with _ | ⟨b, γ'⟩
    · exact absurd hγ.2.1 hne
    · have hbb := hpath b (List.mem_cons_self)
      exact (norm_nonneg _).trans (hb b (by omega) (by omega))
  have hsum : (γ.map fun b => ‖bondDiff U g b‖).sum ≤ γ.length * (SequenceAverages.a0 S * M) := by
    have := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff U g b‖) (SequenceAverages.a0 S * M) (by
      intro z hz
      obtain ⟨b, hbγ, rfl⟩ := List.mem_map.1 hz
      have hbb := hpath b hbγ
      have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
      exact hb b (by omega) (by omega))
    rwa [List.length_map, nsmul_eq_mul] at this
  rw [hγ.2.2] at hsum
  have hdiff : ‖Ad (U.hol γ) (g x') - g x‖ ≤ 2 ^ 8 * (Blocks.d1 x x' * (SequenceAverages.a0 S * M)) :=
    htel.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hw : 0 ≤ r ^ (-β) := Real.rpow_nonneg hr0.le _
  have hr8' := rpow_ratio_le hr0 hr8 hβ0 hβ1
  have hd1r : (Blocks.d1 x x' : ℝ) = r * aB S y := by rw [hr, div_mul_cancel₀ _ haB.ne']
  calc r ^ (-β) * ‖Ad (U.hol γ) (g x') - g x‖
      ≤ r ^ (-β) * (2 ^ 8 * (Blocks.d1 x x' * (SequenceAverages.a0 S * M))) :=
        mul_le_mul_of_nonneg_left hdiff hw
    _ = 2 ^ 8 * (r ^ (-β) * r) * aB S y * (SequenceAverages.a0 S * M) := by rw [hd1r]; ring
    _ ≤ 2 ^ 8 * 8 * aB S y * (SequenceAverages.a0 S * M) := by gcongr
    _ = 2 ^ 11 * (SequenceAverages.a0 S * aB S y) * M := by ring

lemma Ad_brk (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X Y : Mat) : Ad W (brk X Y) = brk (Ad W X) (Ad W Y) := by
  simp only [brk, Ad_sub, Ad_mul_mul]

/-- **The supremum and the modulus of a commutator** `c[X, g]` on `Δ̃(y)`. -/
theorem brk_parts {ι : Type*} [Fintype ι] (U : Config N (SequenceAverages.N0 S)) (y : Bp S) {β : ℝ} (c : ℂ)
    (X : ι → Fine → Mat) (g : Fine → Mat) {X₀ X₁ g₀ g₁ Γ : ℝ} (hX₀ : 0 ≤ X₀) (hX₁ : 0 ≤ X₁) (hg₀ : 0 ≤ g₀)
    (hg₁ : 0 ≤ g₁) (hΓ : 0 ≤ Γ)
    (hXs : ∀ i, ∀ z ∈ blockTilde y, ‖X i z‖ ≤ X₀) (hgs : ∀ z ∈ blockTilde y, ‖g z‖ ≤ g₀)
    (hXh : ∀ i (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      x ≠ x' → IsShortest x x' γ → ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (X i x') - X i x‖ ≤ X₁)
    (hgh : ∀ (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      x ≠ x' → IsShortest x x' γ → ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (g x') - g x‖ ≤ g₁)
    (hT : ∀ (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    supSet (fun i z => c • brk (X i z) (g z)) (blockTilde y) ≤ ‖c‖ * (2 * X₀ * g₀) ∧
    localHolder U β (fun i z => c • brk (X i z) (g z)) y ≤ ‖c‖ * (2 * (X₁ * (Γ * g₀) + X₀ * g₁)) := by
  have hc := norm_nonneg c
  refine ⟨supSet_le _ _ (by positivity) fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, ?_⟩
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_brk_le _ _).trans ?_) hc
    have := hXs i z hz
    have := hgs z hz
    gcongr
  · refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨i, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hd1 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
    set w := ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) with hw
    have hw0 : 0 ≤ w := Real.rpow_nonneg (div_pos hd1 (aB_pos S y)).le _
    have e : Ad (U.hol γ) (c • brk (X i x') (g x')) - c • brk (X i x) (g x) =
        c • (brk (Ad (U.hol γ) (X i x') - X i x) (Ad (U.hol γ) (g x')) +
          brk (X i x) (Ad (U.hol γ) (g x') - g x)) := by
      rw [Ad_smul, Ad_brk, ← smul_sub]
      congr 1
      simp only [brk]
      noncomm_ring
    change w * ‖Ad (U.hol γ) (c • brk (X i x') (g x')) - c • brk (X i x) (g x)‖ ≤ _
    rw [e, norm_smul]
    have hA := hXh i x x' γ hx hx' hne hγ
    have hB := hgh x x' γ hx hx' hne hγ
    have hg' : ‖Ad (U.hol γ) (g x')‖ ≤ Γ * g₀ := (hT x x' γ hx hx' hγ _).trans
      (mul_le_mul_of_nonneg_left (hgs x' hx') hΓ)
    have hXx := hXs i x hx
    have h1 : w * ‖brk (Ad (U.hol γ) (X i x') - X i x) (Ad (U.hol γ) (g x'))‖ ≤ 2 * (X₁ * (Γ * g₀)) := by
      calc w * ‖brk (Ad (U.hol γ) (X i x') - X i x) (Ad (U.hol γ) (g x'))‖
          ≤ w * (2 * ‖Ad (U.hol γ) (X i x') - X i x‖ * ‖Ad (U.hol γ) (g x')‖) :=
            mul_le_mul_of_nonneg_left (norm_brk_le _ _) hw0
        _ = 2 * (w * ‖Ad (U.hol γ) (X i x') - X i x‖) * ‖Ad (U.hol γ) (g x')‖ := by ring
        _ ≤ 2 * X₁ * (Γ * g₀) := by gcongr
        _ = 2 * (X₁ * (Γ * g₀)) := by ring
    have h2 : w * ‖brk (X i x) (Ad (U.hol γ) (g x') - g x)‖ ≤ 2 * (X₀ * g₁) := by
      calc w * ‖brk (X i x) (Ad (U.hol γ) (g x') - g x)‖
          ≤ w * (2 * ‖X i x‖ * ‖Ad (U.hol γ) (g x') - g x‖) :=
            mul_le_mul_of_nonneg_left (norm_brk_le _ _) hw0
        _ = 2 * ‖X i x‖ * (w * ‖Ad (U.hol γ) (g x') - g x‖) := by ring
        _ ≤ 2 * X₀ * g₁ := by gcongr
        _ = 2 * (X₀ * g₁) := by ring
    calc w * (‖c‖ * ‖brk (Ad (U.hol γ) (X i x') - X i x) (Ad (U.hol γ) (g x')) +
          brk (X i x) (Ad (U.hol γ) (g x') - g x)‖)
        ≤ ‖c‖ * (w * ‖brk (Ad (U.hol γ) (X i x') - X i x) (Ad (U.hol γ) (g x'))‖ +
            w * ‖brk (X i x) (Ad (U.hol γ) (g x') - g x)‖) := by
          rw [mul_left_comm, ← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw0) hc
      _ ≤ ‖c‖ * (2 * (X₁ * (Γ * g₀)) + 2 * (X₀ * g₁)) := by gcongr
      _ = ‖c‖ * (2 * (X₁ * (Γ * g₀) + X₀ * g₁)) := by ring

end WalkFamilies
end CoreLean

end
