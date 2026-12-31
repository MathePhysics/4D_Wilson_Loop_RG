module

public import CoreLean.RetainedLinearisingOperators
public import CoreLean.RetainedUnitSupportKernels
public import CoreLean.WilsonLoop.Core.BaseOperators
public import CoreLean.WilsonLoop.Core.FirstFixedPoint
public import CoreLean.WilsonLoop.Core.WeightedNormSums

/-!
# The bounds of the response and of its remainder

At a base the response `𝓡 = H₁Q` and the operator `𝒞 = G₁ - H₁QG₁` satisfy the bounds of
Core, `lem:collar-kernels`(iii), (iv). The bounds of `G₁`, of the averages `Q` and of the minimiser `H₁`
hold in the same weighted maximum norms, for every weight of a small rate, so that they can be composed;
the sums over the intermediate points in the text are not needed. With the weight `e^{-r d(·, y)}` a
maximum is at most the sum `𝖲_κ` of the text (`minimiser_le_determiningSum`).

## Main statements

* `CoreLean.WilsonLoop.HasBaseOperators.response_le`: the bound of `𝓡f` by the values of `f`.
* `CoreLean.WilsonLoop.HasBaseOperators.remainder_le`: the bound of `𝒞(D^*K + Dψ + p)` by the local Hölder
  norms of `K` and `ψ` and the values of `p`.
* `CoreLean.WilsonLoop.HasBaseOperators.response_seen_le`: the first bound of Core, `eq:response-first`.
* `CoreLean.WilsonLoop.HasBaseOperators.remainder_seen_le`: the bound of `𝒞` on a source seen from a site.

## References

* Core, `lem:collar-kernels`(iii), (iv), `eq:base-minimiser`, `eq:base-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {L : ℕ}
  {C : BaseConstants N L} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)}
  {α₁ β γ r : ℝ} {w : WalkLocal.Bp S → ℝ}

/-- **The response is bounded by the values of the form** (Core, `lem:collar-kernels`(iii)): the field norm
of `𝓡f` and the local Hölder norm of its first differences are at most a multiple of the values of `f`, in
the maximum norms of every weight of a rate `r ≤ θ/2`. -/
theorem HasBaseOperators.response_le
    (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) (hr₀ : 0 ≤ r) (hr : r ≤ C.θ / 2) (hw : landauWeightOfRate r w)
    (f : Form1 N (SequenceAverages.N0 S)) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β
        (responseOperator hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J f) ≤
      C.Bd * (2 * retainedAverageWeightLoss S C.P.rate * landauValueNorm w (-1) f) := by
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) := ⟨_, rfl⟩
  obtain ⟨K, ψ, p, hJ, hdiv⟩ := h.exists_divergence
  have hav := h.average
  have hH := hdiv.2.2.1
  rw [← hV] at hJ hav ⊢
  dsimp only at hH
  rw [← hV, ← hJ] at hH
  have hM : 0 ≤ landauValueNorm w (-1) f := landauValueNorm_nonneg w (fun y ↦ (hw.1 y).le) (-1) f
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have hw' : RetainedAverageWeight S C.P.rate w :=
    WalkFamilies.weight_rate_mono (by linarith only [hr, C.θ_le, C.rate_pos]) hw
  obtain ⟨g, hg⟩ : ∃ g : LBond S → Matrix (Fin N) (Fin N) ℂ,
    g = Qseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V f :=
    ⟨_, rfl⟩
  have hQ : ∀ c, retainedAverageLayerWeight S w (-1) c * ‖g c‖ ≤
      2 * retainedAverageWeightLoss S C.P.rate * landauValueNorm w (-1) f := by
    rw [hg]
    exact ((hav.weighted_bounds w hw' (-1) (by norm_num)).1 f (landauValueNorm w (-1) f) hM
      fun i x ↦ RetainedSmallField.le_landauValueNorm w (-1) f i x)
  have hres : responseOperator hG ΩD V J f =
      dirichletH1 hG ΩD V J (extendLayerData S (retainedLayerRestrictL ΩD g)) := by
    rw [← retainedLayerExtendL_eq, dirichletH1_extend_restrict, hg]
    rfl
  rw [hres]
  exact hH (dirichletH1 hG ΩD V J) (by simp) w r hr₀ hr hw (retainedLayerRestrictL ΩD g)
    (2 * retainedAverageWeightLoss S C.P.rate * landauValueNorm w (-1) f) (by positivity) fun c ↦ hQ c.val

/-- **The bound of the operator `𝒞`** (Core, `lem:collar-kernels`(iv)): for a source `D^*K + Dψ + p` the
field norm of `𝒞(D^*K + Dψ + p)` and the local Hölder norm of its first differences are at most a multiple
of the local Hölder norms of `K` and `ψ` and of the values of `p`, in the maximum norms of every weight of a
rate `r ≤ θ/2`. -/
theorem HasBaseOperators.remainder_le
    (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) (hr₀ : 0 ≤ r) (hr : r ≤ C.θ / 2) (hw : landauWeightOfRate r w)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β
        (responseRemainder hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J
          (landauDivergenceCurrent (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) K ψ p)) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) *
        retainedDivergenceOperatorSourceNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) w β K ψ p := by
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hres := fun f ↦ h.response_le hr₀ hr hw f
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) := ⟨_, rfl⟩
  obtain ⟨K₀, ψ₀, p₀, hJ, hdiv⟩ := h.exists_divergence
  have hF := hdiv.2.1
  rw [← hV] at hJ hres ⊢
  dsimp only at hF
  rw [← hV, ← hJ] at hF
  obtain ⟨u, hu⟩ : ∃ u : Form1 N (SequenceAverages.N0 S),
    u = dirichletG1 hG ΩD V J (landauDivergenceCurrent V K ψ p) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = retainedDivergenceOperatorSourceNorm V w β K ψ p := ⟨_, rfl⟩
  have hw' : landauWeightOfRate (C.P.rate / 8) w :=
    WalkFamilies.weight_rate_mono (by linarith only [hr, C.θ_le, C.rate_pos]) hw
  have h₁ : landauFieldNorm V w u ≤ C.Bd * n ∧ retainedDivergenceOperatorGradientNorm V w β u ≤ C.Bd * n := by
    rw [hu, hn]
    exact hF (dirichletG1 hG ΩD V J) (by simp) w hw' K ψ p
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have h₂ : landauValueNorm w (-1) u ≤ C.Bd * n := (le_max_left _ _).trans h₁.1
  have h₃ : responseRemainder hG ΩD V J (landauDivergenceCurrent V K ψ p) =
      u - responseOperator hG ΩD V J u := by rw [hu]; rfl
  rw [h₃, ← hn]
  refine (retained_divergence_response_norm_sub_le V w hw.1 β u (responseOperator hG ΩD V J u)).trans ?_
  have h₄ : retainedDivergenceOperatorResponseNorm V w β (responseOperator hG ΩD V J u) ≤
      C.Bd * (2 * retainedAverageWeightLoss S C.P.rate * (C.Bd * n)) :=
    (hres u).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) hBd)
  have h₅ : retainedDivergenceOperatorResponseNorm V w β u ≤ C.Bd * n + C.Bd * n := add_le_add h₁.1 h₁.2
  calc retainedDivergenceOperatorResponseNorm V w β u +
        retainedDivergenceOperatorResponseNorm V w β (responseOperator hG ΩD V J u)
      ≤ (C.Bd * n + C.Bd * n) + C.Bd * (2 * retainedAverageWeightLoss S C.P.rate * (C.Bd * n)) := add_le_add h₅ h₄
    _ = 2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) * n := by ring

/-- The transports of the background along the short paths from a site increase the norm by at most the
factor `2`. -/
theorem HasBaseOperators.norm_Ad_hol_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    {x x' : Site (SequenceAverages.N0 S)} {π : List (Bond (SequenceAverages.N0 S))}
    (hπ : Transports.IsShortest x x' π) (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad ((AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)).hol π) Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hsc : S.toDomSeq.sc (SmallFieldBlocks.bc S.toDomSeq x) = S.toDomSeq.sc x :=
    SmallFieldBlocks.sc_bc S.toDomSeq x
  refine hc.transports ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ x π (Or.inl ?_) hπ.1 ?_ Z
  · rw [hsc]; exact WalkFamilies.dinf_bc_lt (S := S) x
  · rw [hsc, hπ.2.2]; exact hd

/-- **The first bound of the response** (Core, `eq:response-first`), for a form which is seen from the site
`x`: if `b(z)‖f(z)‖ ≤ m e^{κ d(x, z)}` with `κ ≤ θ/2`, then `b‖(𝓡f)(x)‖`, `b²‖(∇𝓡f)(x)‖` and, up to the factor
`(|x' - x|₁/b)^β`, `b²` times the increments of the first differences are at most a multiple of `m`. -/
theorem HasBaseOperators.response_seen_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hRM : 10 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) {κ m : ℝ}
    (hκ : 0 ≤ κ) (hκθ : κ ≤ C.θ / 2) (hm : 0 ≤ m) (x : Site (SequenceAverages.N0 S))
    {f : Form1 N (SequenceAverages.N0 S)}
    (hf : ∀ i z, vectorBlockSpacing S z * ‖f i z‖ ≤ m * Real.exp (κ * S.dF x z)) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
        (WalkFamilies.pfWeight S κ ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β
        (responseOperator hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J f) ≤
      2 * C.Bd * retainedAverageWeightLoss S C.P.rate * Real.exp (κ * (8 * S.L)) * m := by
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h₁ := landauValueNorm_pfWeight_le (S := S) (by linarith only [hRM, hL₀]) hκ le_rfl hm 1 x
    (f := f) (fun i z ↦ by rw [pow_one]; exact hf i z)
  rw [Nat.cast_one] at h₁
  calc _ ≤ C.Bd * (2 * retainedAverageWeightLoss S C.P.rate * landauValueNorm (WalkFamilies.pfWeight S κ
          ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) (-1) f) :=
        h.response_le hκ hκθ (WalkFamilies.pfWeight_rate hκ _) f
    _ ≤ C.Bd * (2 * retainedAverageWeightLoss S C.P.rate * (Real.exp (κ * (8 * S.L)) * m)) := by gcongr
    _ = _ := by ring

/-- **The bound of `𝒞` on a source which is seen from the site `x`** (Core, `eq:base-remainder`, as it is used
in the proof of `lem:collar-response`): for `D^*K + Dψ + p` with local Hölder bounds `m₁`, `m₂` of `K` and `ψ`
and `b(z)³‖p(z)‖ ≤ m₃ e^{κ d(x, z)}`, all of the rate `κ ≤ θ/2`. -/
theorem HasBaseOperators.remainder_seen_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {κ m₁ m₂ m₃ : ℝ} (hκ : 0 ≤ κ) (hκθ : κ ≤ C.θ / 2)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃) (x : Site (SequenceAverages.N0 S))
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)}
    (hK : IsHolderSeen (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) x β κ m₁
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2))
    (hψ : IsHolderSeen (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) x β κ m₂ (fun _ : Unit ↦ ψ))
    (hp : ∀ i z, vectorBlockSpacing S z ^ 3 * ‖p i z‖ ≤ m₃ * Real.exp (κ * S.dF x z)) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
        (WalkFamilies.pfWeight S κ ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β
        (responseRemainder hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J
          (landauDivergenceCurrent (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) K ψ p)) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) * Real.exp (κ * (8 * S.L)) *
        (m₁ + m₂ + m₃) := by
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have hexp : Real.exp (κ * (4 * S.L)) ≤ Real.exp (κ * (8 * S.L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [(Nat.cast_nonneg S.L : (0 : ℝ) ≤ S.L)]) hκ)
  have h₁ := (hK.landauLocalHolderNorm_le hRM hκ le_rfl hm₁).trans (mul_le_mul_of_nonneg_right hexp hm₁)
  have h₂ := (hψ.landauLocalHolderNorm_le hRM hκ le_rfl hm₂).trans (mul_le_mul_of_nonneg_right hexp hm₂)
  have h₃ := landauValueNorm_pfWeight_le (S := S) hRM hκ le_rfl hm₃ 3 x (f := p) hp
  rw [Nat.cast_ofNat] at h₃
  refine (h.remainder_le hκ hκθ (WalkFamilies.pfWeight_rate hκ _) K ψ p).trans ?_
  rw [mul_assoc (2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold retainedDivergenceOperatorSourceNorm
  linarith only [h₁, h₂, h₃]

end CoreLean.WilsonLoop
