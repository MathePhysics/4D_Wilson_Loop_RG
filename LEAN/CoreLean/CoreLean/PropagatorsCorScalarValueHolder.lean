import CoreLean.PropagatorsCorScalarWeighted
import CoreLean.WalkVectorDirichletHolderValue

/-! Scalar value Hölder bounds from the covariant first differences. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds Transports LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Bnd" => Bond (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "radius[" y "]" => S.L ^ S.toDomSeq.sc (y : Bp S).1

set_option maxHeartbeats 1800000 in
-- Reuse the path telescoping and the cutoff product inequality on a constant-index family.
/-- The cutoff scalar Hölder estimate from the value bound on the
enlarged block and the edge bound on the block of twice the radius. -/
theorem scalar_cutoff_holder_of_covariant_edges (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (f : Form) (ζ : Fine → ℝ) {β Z₀ Zβ C F E : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hC : 1 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hValue : ∀ x, Blocks.dinf x y.1 < radius[y] → ‖f x‖ ≤ F)
    (hEdge : ∀ b : Bnd, Blocks.dinf b.site y.1 < 2 * radius[y] →
      Blocks.dinf b.plus y.1 < 2 * radius[y] → ‖bondDiff V f b‖ ≤ E)
    (hTrans : VectorBlockTransports S V y C) :
    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) • f x) +
      ‖fun x => (ζ x : ℂ) • f x‖ ≤ (Z₀ + C * Zβ) * F + Z₀ * C * E * aB S y := by
  let v : Form1 N (SequenceAverages.N0 S) := fun _ => f
  let D := C * E * aB S y
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC₀ hE) (aB_pos S y).le
  have hMod (i : Fin 4) (x x' : Fine) (γ : List Bnd) (hx : Blocks.dinf x y.1 < radius[y])
      (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ radius[y]) (hγ : IsShortest x x' γ) :
      ‖Ad (V.hol γ) (v i x') - v i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ β * D := by
    let t := (Blocks.d1 x x' : ℝ) / aB S y
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).mpr (by
      dsimp only [aB]; exact_mod_cast hd)
    have hpow : t ≤ t ^ β := by
      rcases hβ.eq_or_lt with hzero | hpos
      · rw [← hzero, Real.rpow_zero]
        exact ht₁
      · exact LocalLaplacian.rpow_ge_self ht ht₁ hpos hβ₁
    have hPrefix (δ : List Bnd) (hδ : δ <+: γ) (Z : Mat) :
        ‖Ad (1 : Matˣ) (Ad (V.hol δ) Z)‖ ≤ C * ‖Z‖ := by
      rw [Ad_one]
      have hP : IsPath x δ := by
        obtain ⟨l, hl⟩ := hδ
        exact (isPath_append.mp (hl.symm ▸ hγ.1)).1
      exact hTrans x δ (Or.inl hx) hP (hδ.length_le.trans (hγ.2.2.trans_le hd)) Z
    have hT := telescope_le V f γ x 1 hγ.1 hPrefix
    rw [Ad_one, hγ.2.1] at hT
    have hSum : (γ.map fun b => ‖bondDiff V f b‖).sum ≤ γ.length * E := by
      have h := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff V f b‖) E (fun s hs => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hSite, hPlus⟩ := between_of_shortest hγ b hb
        have hNear (z : Fine) (hz : Blocks.d1 x z ≤ radius[y]) :
            Blocks.dinf z y.1 < 2 * radius[y] := by
          have hTri := Blocks.dinf_triangle z x y.1
          have hStep : Blocks.dinf z x ≤ Blocks.d1 x z := by
            rw [Blocks.dinf_comm]
            exact Blocks.dinf_le_d1 _ _
          omega
        exact hEdge b (hNear _ (by omega)) (hNear _ (by omega)))
      simpa only [List.length_map, nsmul_eq_mul] using h
    change ‖Ad (V.hol γ) (f x') - f x‖ ≤ t ^ β * D
    refine hT.trans ((mul_le_mul_of_nonneg_left hSum hC₀).trans ?_)
    rw [hγ.2.2]
    calc
      _ = t * D := by dsimp only [t, D]; field_simp [(aB_pos S y).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hD
  have hBound := vector_cutoff_holder_le_of_local V y v ζ hC hF hD hZ₀ hZβ hTrans
    hζ.supported hζ.norm_le hζ.modulus (fun _ => hValue) hMod
  have hHolder : holderNorm S.L (S.toDomSeq.sc y.1) V β
      (fun (_ : Unit) x => (ζ x : ℂ) • f x) ≤ Z₀ * D + C * Zβ * F :=
    (holderNorm_le_iff (by positivity)).mpr fun _ x x' γ hne hd hγ =>
      (le_holderNorm (f := fun i x => (ζ x : ℂ) • v i x) (0 : Fin 4) hne hd hγ).trans hBound
  have hSup : ‖fun x => (ζ x : ℂ) • f x‖ ≤ Z₀ * F := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hZ₀ hF)).mpr fun x => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : Blocks.dinf x y.1 < radius[y]
    · exact mul_le_mul (hζ.norm_le x) (hValue x hx) (norm_nonneg _) hZ₀
    · simpa only [hζ.supported x (le_of_not_gt hx), abs_zero, zero_mul] using mul_nonneg hZ₀ hF
  exact (add_le_add hHolder hSup).trans_eq (by dsimp only [D]; ring)

local notation "a₀" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

private theorem forward_bondDiff_eq_signed_difference (V : Config N (SequenceAverages.N0 S))
    (f : Form) (b : Bnd) (hb : b.pos = true) :
    bondDiff V f b = (a₀ : ℂ) • physicalScalarDifference S V true b.dir f b.site := by
  have ha : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (SequenceAverages.a0_pos S).ne'
  obtain ⟨x, i, e⟩ := b
  cases e
  · contradiction
  · rw [physicalScalarDifference_apply]
    simp only [bondDiff, Bond.plus, Config.val, ite_true, Dfw, smul_smul, mul_inv_cancel₀ ha, one_smul]

private theorem bondDiff_eq_neg_Ad_reverse (V : Config N (SequenceAverages.N0 S)) (f : Form) (b : Bnd) :
    bondDiff V f b = -Ad (V.val b) (bondDiff V f b.rev) := by
  simp only [bondDiff, Bond.rev_site, Bond.rev_plus, Config.val_rev, Ad_sub, ← Ad_mul,
    mul_inv_cancel, Ad_one, neg_sub]

set_option maxHeartbeats 2500000 in
-- Compare weights with the output block before applying the scalar cutoff product estimate.
/-- Weighted values of order minus two and forward gradients of order
minus three give a weighted cutoff Hölder bound of order minus two.
The reverse bond uses the same forward difference at its other end. -/
theorem scalar_cutoff_holder_of_weighted_orders (V : Config N (SequenceAverages.N0 S))
    (y base : Bp S) (f : Form) (ζ : Fine → ℝ) {β ρ Z₀ Zβ C B₀ B₁ : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hValue : ∀ (p : Bp S) x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f x‖ ≤ spacing[p] ^ (-2 : ℤ) * B₀)
    (hForward : ∀ (p : Bp S) κ x, x ∈ block[p] →
      weight[ρ,p,base] * ‖physicalScalarDifference S V true κ f x‖ ≤ spacing[p] ^ (-3 : ℤ) * B₁) :
    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) • f x) +
      ‖fun x => (ζ x : ℂ) • f x‖ ≤
      (Real.exp (ρ * (8 * S.L + 2)) * spacing[y] ^ (-2 : ℤ) / weight[ρ,y,base]) *
        ((Z₀ + C * Zβ) * (S.L : ℝ)^2 * B₀ + Z₀ * C^2 * (S.L : ℝ)^3 * B₁) := by
  let centre (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let Ew := Real.exp (ρ * (8 * S.L + 2))
  let w (p : Bp S) := weight[ρ,p,base]
  let M := (S.L : ℝ)^2 * spacing[y] ^ (-2 : ℤ) * Ew * B₀ / w y
  let K := (S.L : ℝ)^3 * spacing[y] ^ (-3 : ℤ) * Ew * B₁ / w y
  let E := C * (a₀ * K)
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)
  have hw (p : Bp S) : 0 < w p := Real.exp_pos _
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) ≤ S.L := by positivity
  have hRM' : 2 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL]
  have hNear (x : Fine) (hx : Blocks.dinf x y.1 < 2 * radius[y]) (k : ℕ)
      {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
      (hW : w (centre x) * u ≤ spacing[centre x] ^ (-(k : ℤ)) * B) :
      u ≤ (S.L : ℝ)^k * spacing[y] ^ (-(k : ℤ)) * Ew * B / w y := by
    let p := centre x
    have hxr : (Blocks.dinf x y.1 : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
    have hd : dB S y p ≤ 8 * S.L + 2 := by
      have he := dF_cube_le S hRM' hxr
      have hbc := dF_bc_le S x
      have ht := S.dF_triangle y.1 x p.1
      dsimp only [dB, p, centre] at *
      linarith only [he, hbc, ht]
    have hScale : spacing[y] ≤ (S.L : ℝ) * spacing[p] := by
      have hj : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 1 := by
        simpa only [p, centre, sc_bc] using sc_cube_ge S hRM hxr
      have ht := pow_le_pow_right₀ hL hj
      calc
        spacing[y] ≤ a₀ * (S.L : ℝ) ^ (S.toDomSeq.sc p.1 + 1) :=
          mul_le_mul_of_nonneg_left ht (SequenceAverages.a0_pos S).le
        _ = (S.L : ℝ) * spacing[p] := by rw [pow_succ, aB]; ring
    have hi : spacing[p]⁻¹ ≤ (S.L : ℝ) / spacing[y] := (le_div_iff₀ (hs y)).mpr (by
      calc
        _ = spacing[y] / spacing[p] := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ _ := (div_le_iff₀ (hs p)).mpr hScale)
    have hScaleK : spacing[p] ^ (-(k : ℤ)) ≤ (S.L : ℝ)^k * spacing[y] ^ (-(k : ℤ)) := by
      simpa only [zpow_neg, zpow_natCast, div_pow, inv_pow, div_eq_mul_inv, mul_pow] using
        pow_le_pow_left₀ (inv_nonneg.mpr (hs p).le) hi k
    have hExp : w y ≤ Ew * w p := by
      dsimp only [w, Ew]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := (S.dF_triangle y.1 p.1 base.1).trans (add_le_add hd (le_refl (S.dF p.1 base.1)))
      exact (mul_le_mul_of_nonneg_left ht hρ).trans_eq (by dsimp only [dB]; ring)
    refine (le_div_iff₀ (hw y)).mpr ?_
    calc
      _ ≤ u * (Ew * w p) := mul_le_mul_of_nonneg_left hExp hu
      _ = Ew * (w p * u) := by ring
      _ ≤ Ew * (spacing[p] ^ (-(k : ℤ)) * B) := mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
      _ ≤ Ew * (((S.L : ℝ)^k * spacing[y] ^ (-(k : ℤ))) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScaleK hB) (Real.exp_pos _).le
      _ = _ := by ring
  have hFwd (κ : Fin 4) (x : Fine) (hx : Blocks.dinf x y.1 < 2 * radius[y]) :
      ‖physicalScalarDifference S V true κ f x‖ ≤ K := by
    have ht := hNear x hx 3 (norm_nonneg _) hB₁ (hForward (centre x) κ x (mem_blk_bc S x))
    exact ht
  have hPoint (x : Fine) (hx : Blocks.dinf x y.1 < radius[y]) : ‖f x‖ ≤ M :=
    hNear x (by omega) 2 (norm_nonneg _) hB₀ (hValue (centre x) x (mem_blk_bc S x))
  have hK : 0 ≤ K :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL₀ _) (zpow_pos (hs y) _).le)
      (Real.exp_pos _).le) hB₁) (hw y).le
  have hM : 0 ≤ M :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL₀ _) (zpow_pos (hs y) _).le)
      (Real.exp_pos _).le) hB₀) (hw y).le
  have hEdge (b : Bnd) (hx : Blocks.dinf b.site y.1 < 2 * radius[y])
      (hz : Blocks.dinf b.plus y.1 < 2 * radius[y]) : ‖bondDiff V f b‖ ≤ E := by
    have hForwardEdge (b' : Bnd) (hb' : b'.pos = true) (hnear : Blocks.dinf b'.site y.1 < 2 * radius[y]) :
        ‖bondDiff V f b'‖ ≤ a₀ * K := by
      rw [forward_bondDiff_eq_signed_difference V f b' hb', norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
      exact mul_le_mul_of_nonneg_left (hFwd b'.dir b'.site hnear) (SequenceAverages.a0_pos S).le
    by_cases hb : b.pos = true
    · exact (hForwardEdge b hb hx).trans (le_mul_of_one_le_left (mul_nonneg (SequenceAverages.a0_pos S).le hK) hC)
    have hrev : b.rev.pos = true := by
      obtain ⟨x, i, e⟩ := b
      cases e <;> simp_all [Bond.rev]
    have hTransport (Z : Mat) : ‖Ad (V.val b) Z‖ ≤ C * ‖Z‖ := by
      have hInside : Blocks.dinf b.site (centre b.site).1 < radius[centre b.site] := by
        have h := dinf_lt_of_blk S (mem_blk_bc S b.site)
        exact_mod_cast h
      have hLen : [b].length ≤ radius[centre b.site] := by
        simp only [List.length_singleton]
        exact pow_pos S.Lpos _
      have h := hTrans (centre b.site) b.site [b] (Or.inl hInside) ⟨rfl, trivial⟩ hLen Z
      simpa [Config.hol] using h
    rw [bondDiff_eq_neg_Ad_reverse, norm_neg]
    exact (hTransport _).trans (mul_le_mul_of_nonneg_left
      (hForwardEdge b.rev hrev (by simpa only [Bond.rev_site] using hz)) hC₀)
  have hCut := scalar_cutoff_holder_of_covariant_edges V y f ζ hβ hβ₁ hZ₀ hZβ hC
    hM (mul_nonneg hC₀ (mul_nonneg (SequenceAverages.a0_pos S).le hK)) hζ hPoint hEdge (hTrans y)
  refine hCut.trans_eq ?_
  have hS : spacing[y] ^ (-3 : ℤ) * spacing[y] = spacing[y] ^ (-2 : ℤ) := by
    calc
      _ = spacing[y] ^ (-3 : ℤ) * spacing[y] ^ (1 : ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ (hs y).ne']; norm_num
  have hTE : Z₀ * C * E * aB S y =
      (Ew * spacing[y] ^ (-2 : ℤ) / w y) * (Z₀ * C^2 * (S.L : ℝ)^3 * B₁) := by
    calc
      _ = Ew * (Z₀ * C^2 * (S.L : ℝ)^3 * B₁) * (spacing[y] ^ (-3 : ℤ) * spacing[y]) / w y := by
        dsimp only [E, K]
        ring
      _ = _ := by rw [hS]; ring
  rw [hTE]
  change _ = (Ew * spacing[y] ^ (-2 : ℤ) / w y) * _
  dsimp only [M]
  ring

end

end CoreLean.WalkLocal
