module

public import CoreLean.ParamFieldK
public import CoreLean.DW2a
public import CoreLean.GWG2
public import CoreLean.SupW2
public import CoreLean.ContourGauge
public import CoreLean.LocalUnitsEnvelopes

@[expose] public section

/-!
# `prop:parameter-field`(viii): the bonds near `Z(σ)` and the forms of a source

At a quadruple admissible for `𝔔_X` on `Y(σ)` the bonds with an end in `Z(σ)` lie in `□̃⁹` of a cube, where the
configuration is `e^{iB}U₀` with `a_j‖B‖ ≤ c_cube`, so that `‖Ad_{𝐔(b)^{-1}}X‖ ≤ 2‖X‖` (`pf_bond_Ad_le`). The forms of
a source are bounded at every site by its block norm (`divKind_pointwise`): `a²‖K'‖, a²‖ψ'‖, a³‖p'‖ ≤ a³[𝔰']`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  LatticePaths BlockHolonomies Filter Topology SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

omit hD in
/-- A neighbour below a site of `□̃^r` lies in `□̃^{r+1}`. -/
lemma enl_sub_unit {q : Cube S hM hR} {r : ℕ} {z : Fine} (hz : z ∈ enl q r) (μ : Fin 4) :
    z - unit _ μ ∈ enl q (r + 1) := by
  have hz' : dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((r : ℕ) + 1 : ℝ) * sM S q.1 := hz
  show dist (S.ef (z - unit _ μ)) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  have h1 : dist (S.ef (z - unit _ μ)) (S.ef z) ≤ SequenceAverages.a0 S := by
    rw [dist_comm]; exact dist_ef_sub_unit z μ
  have h2 := dist_triangle (S.ef (z - unit _ μ)) (S.ef z) (cubeC hM hR (q := q))
  have hsp : SequenceAverages.a0 S ≤ sp S.L S.k q.1 := by
    have : SequenceAverages.a0 S = sp S.L S.k 0 := by unfold sp; simp [SequenceAverages.a0]
    rw [this]; exact sp_le_of_le (Nat.zero_le _)
  have hsM : sp S.L S.k q.1 ≤ sM S q.1 := by
    have e : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
    rw [e]
    have h1' : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h0 := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
    nlinarith only [h1', h0]
  push_cast at hz' ⊢
  linarith only [h1, h2, hz', hsp, hsM]

/-- **The bonds with an end in `Z(σ)`**: `‖Ad_{𝐔(b)^{-1}}X‖ ≤ 2‖X‖`. -/
theorem pf_bond_Ad_le [NeZero N] {G : GaugeGroup N} {RW : ℕ} {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {ccube cE γ β : ℝ} {RX : ℕ} (hc512 : ccube ≤ 1 / 512) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    {i : Fin 4} {z : Fine}
    (hz : S.ef z ∈ ZSigma hD m n Yc σ ∨ S.ef (z + unit _ i) ∈ ZSigma hD m n Yc σ) (X : Mat) :
    ‖Ad (Φ.U i z)⁻¹ X‖ ≤ 2 * ‖X‖ := by
  have hinj : Function.Injective S.ef := Lattices.emb_injective S.Lpos (SequenceAverages.N0_eq S)
  -- the bond lies in `□̃⁵` of a cube with `□̃⁹ ⊆ Y(σ)`
  obtain ⟨q, hq, hY, hz5, hz5'⟩ : ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧
      enl q 9 ⊆ YSigma (S := S) m n Yc σ ∧ z ∈ enl q 5 ∧ z + unit _ i ∈ enl q 5 := by
    rcases hz with ⟨q, hq, hY, w, hw, hwe⟩ | ⟨q, hq, hY, w, hw, hwe⟩
    · have : w = z := hinj hwe
      subst this
      exact ⟨q, hq, hY, enl_mono q (by norm_num) hw, enl_mono q (by norm_num) (enl_add_unit hw i)⟩
    · have : w = z + unit _ i := hinj hwe
      subst this
      have h1 := enl_sub_unit hw i
      rw [add_sub_cancel_right] at h1
      exact ⟨q, hq, hY, enl_mono q (by norm_num) h1, enl_mono q (by norm_num) hw⟩
  have h9 : z ∈ enl q 9 := enl_mono q (by norm_num) hz5
  have h9' : z + unit _ i ∈ enl q 9 := enl_mono q (by norm_num) hz5'
  obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hY)
  simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
  obtain ⟨⟨α, α₁, hα0, hα₁0, hlt, U0, B, hV, A, v, hvG, hAl, -, hgauge, hsmall, -⟩, -⟩ := hv
  have hU0 : U0 i z ∈ G.carrier := by
    have hg := hgauge i z h9 h9'
    have e : U0 i z = (v z)⁻¹ * expU (Complex.I • A i z) * v (z + unit _ i) := by
      rw [← hg]; simp only [Config.gauge]; group
    rw [e]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hvG z)) (RelativeAverage.exp_mem_of_lie G (hAl i z)))
      (hvG _)
  have hLq : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hB : ‖B i z‖ ≤ 1 / 512 := by
    have h := (hsmall i z h9 h9').2
    have hB0 := norm_nonneg (B i z)
    have h2 : (S.L : ℝ) ^ (q.1 : ℕ) * ‖B i z‖ ≤ ccube := h.trans (by linarith only [hα0, hlt])
    nlinarith only [h2, hLq, hB0, hc512]
  obtain ⟨k1, k2⟩ := bond_norm_le (G.unitary _ hU0) (B i z)
  rw [hV i z h9 h9']
  set W := AverageHolo.moveC U0 B i z
  have hW : ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ ≤ Real.exp ‖B i z‖ := k1
  have hWi : ‖(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Mat)‖ ≤ Real.exp ‖B i z‖ := k2
  have hAd : ‖Ad W⁻¹ X‖ ≤ ‖(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Mat)‖ * ‖X‖ *
      ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ := by
    unfold Ad
    rw [inv_inv]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have he : Real.exp ‖B i z‖ * Real.exp ‖B i z‖ ≤ 2 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (‖B i z‖ + ‖B i z‖) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith only [hB])
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (1 / 2)
    have h5 : Real.exp (1 / 2) ≤ 2 := by nlinarith only [h2, h3, h4]
    exact h1.trans h5
  have hX0 := norm_nonneg X
  calc ‖Ad W⁻¹ X‖ ≤ ‖(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Mat)‖ * ‖X‖ *
        ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ := hAd
    _ ≤ Real.exp ‖B i z‖ * ‖X‖ * Real.exp ‖B i z‖ := by gcongr
    _ = (Real.exp ‖B i z‖ * Real.exp ‖B i z‖) * ‖X‖ := by ring
    _ ≤ 2 * ‖X‖ := mul_le_mul_of_nonneg_right he hX0

omit hD in
/-- **The forms of a source are bounded at every site by its block norm** at the point `bcB x` of the block of `x`:
`a²‖K'‖, a²‖ψ'‖, a³‖p'‖ ≤ a³[𝔰']`. -/
lemma divKind_pointwise [NeZero N] (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (s : Src) (x : Fine) :
    (∀ i j, vectorBlockSpacing S x ^ 2 * ‖s.1 i j x‖ ≤
      (SequenceAverages.a0 S * aB S (bcB S x)) ^ 3 * (divKind (N := N) (S := S) β).blk U s (bcB S x)) ∧
    vectorBlockSpacing S x ^ 2 * ‖s.2.1 x‖ ≤
      (SequenceAverages.a0 S * aB S (bcB S x)) ^ 3 * (divKind (N := N) (S := S) β).blk U s (bcB S x) ∧
    ∀ i, vectorBlockSpacing S x ^ 3 * ‖s.2.2 i x‖ ≤
      (SequenceAverages.a0 S * aB S (bcB S x)) ^ 3 * (divKind (N := N) (S := S) β).blk U s (bcB S x) := by
  set y := bcB S x
  have hspc : vectorBlockSpacing S x = SequenceAverages.a0 S * aB S y := by
    show SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x =
      SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq x)
    rw [SmallFieldBlocks.sc_bc]
  have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hx : x ∈ blockTilde y := blockOf_sub_tilde y (mem_blockOf_bcB x)
  have hxb : x ∈ (blockOf y : Set Fine) := mem_blockOf_bcB x
  have h1 := CoreLean.WalkFamilies.supSet_nonneg (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y)
  have h2 := localHolder_nonneg U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y
  have h3 := CoreLean.WalkFamilies.supSet_nonneg (fun _ : Unit => s.2.1) (blockTilde y)
  have h4 := localHolder_nonneg U β (fun _ : Unit => s.2.1) y
  have h5 := CoreLean.WalkFamilies.supSet_nonneg s.2.2 (blockOf y : Set Fine)
  have hblk : (divKind (N := N) (S := S) β).blk U s y = supSet s.2.2 (blockOf y : Set Fine) +
      (SequenceAverages.a0 S * aB S y)⁻¹ * (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y + supSet (fun _ : Unit => s.2.1) (blockTilde y) +
        localHolder U β (fun _ : Unit => s.2.1) y) := rfl
  have hinv : 0 < (SequenceAverages.a0 S * aB S y)⁻¹ := inv_pos.2 ha
  have ecube : ∀ t : ℝ, (SequenceAverages.a0 S * aB S y) ^ 3 * ((SequenceAverages.a0 S * aB S y)⁻¹ * t) =
      (SequenceAverages.a0 S * aB S y) ^ 2 * t := fun t => by field_simp
  refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
  · have hK : ‖s.1 i j x‖ ≤ supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) :=
      (norm_le_pi_norm (fun k : Fin 4 × Fin 4 => s.1 k.1 k.2 x) (i, j)).trans
        (norm_le_supSet (fun k : Fin 4 × Fin 4 => s.1 k.1 k.2) hx)
    have hb : (SequenceAverages.a0 S * aB S y)⁻¹ * supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) ≤
        (divKind (N := N) (S := S) β).blk U s y := by
      rw [hblk]
      have := mul_le_mul_of_nonneg_left (show supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) ≤
        supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y + supSet (fun _ : Unit => s.2.1) (blockTilde y) +
          localHolder U β (fun _ : Unit => s.2.1) y by linarith only [h2, h3, h4]) hinv.le
      linarith only [this, h5]
    calc vectorBlockSpacing S x ^ 2 * ‖s.1 i j x‖ ≤ (SequenceAverages.a0 S * aB S y) ^ 2 *
          supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) := by
          rw [hspc]; exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = (SequenceAverages.a0 S * aB S y) ^ 3 * ((SequenceAverages.a0 S * aB S y)⁻¹ *
          supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y)) := (ecube _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · have hψ : ‖s.2.1 x‖ ≤ supSet (fun _ : Unit => s.2.1) (blockTilde y) :=
      (norm_le_pi_norm (fun _ : Unit => s.2.1 x) ()).trans (norm_le_supSet (fun _ : Unit => s.2.1) hx)
    have hb : (SequenceAverages.a0 S * aB S y)⁻¹ * supSet (fun _ : Unit => s.2.1) (blockTilde y) ≤
        (divKind (N := N) (S := S) β).blk U s y := by
      rw [hblk]
      have := mul_le_mul_of_nonneg_left (show supSet (fun _ : Unit => s.2.1) (blockTilde y) ≤
        supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y + supSet (fun _ : Unit => s.2.1) (blockTilde y) +
          localHolder U β (fun _ : Unit => s.2.1) y by linarith only [h1, h2, h4]) hinv.le
      linarith only [this, h5]
    calc vectorBlockSpacing S x ^ 2 * ‖s.2.1 x‖ ≤ (SequenceAverages.a0 S * aB S y) ^ 2 *
          supSet (fun _ : Unit => s.2.1) (blockTilde y) := by
          rw [hspc]; exact mul_le_mul_of_nonneg_left hψ (sq_nonneg _)
      _ = (SequenceAverages.a0 S * aB S y) ^ 3 * ((SequenceAverages.a0 S * aB S y)⁻¹ *
          supSet (fun _ : Unit => s.2.1) (blockTilde y)) := (ecube _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · have hp : ‖s.2.2 i x‖ ≤ supSet s.2.2 (blockOf y : Set Fine) :=
      (norm_le_pi_norm (fun k => s.2.2 k x) i).trans (norm_le_supSet s.2.2 hxb)
    have hb : supSet s.2.2 (blockOf y : Set Fine) ≤ (divKind (N := N) (S := S) β).blk U s y := by
      rw [hblk]
      have := mul_nonneg hinv.le (show 0 ≤ supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y + supSet (fun _ : Unit => s.2.1) (blockTilde y) +
        localHolder U β (fun _ : Unit => s.2.1) y by linarith only [h1, h2, h3, h4])
      linarith only [this]
    calc vectorBlockSpacing S x ^ 3 * ‖s.2.2 i x‖ ≤ (SequenceAverages.a0 S * aB S y) ^ 3 *
          supSet s.2.2 (blockOf y : Set Fine) := by
          rw [hspc]; exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end WalkFamilies
end CoreLean
