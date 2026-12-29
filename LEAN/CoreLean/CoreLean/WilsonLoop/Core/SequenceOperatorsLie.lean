module

public import CoreLean.WilsonLoop.Core.GaugeFieldValues
public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne

/-!
# The operators of the `0`-forms of a sequence preserve the `𝔤`-valued forms

The block average `(Q'(V)λ)(y) = L⁻⁴ Σ_x Ad_{V(y, x)} λ(x)` (Core `eq:block-average`) commutes with
every pointwise real linear map which commutes with `Ad(G)`, if the transports `V(y, x)` of the
blocks lie in `G`.  The projection `π` onto `𝔤^c` and the conjugate transpose are such maps.  So the
average `Q'(U)` of a sequence and its transpose `Q'(U)^*` commute with both, if the transports of
the averaged configurations `M^i(U)` lie in `G` (`SequenceOperators.HasTransportsIn`), and they
preserve the `𝔤`-valued forms (`GaugeGroup.LieSpace.preservesLie_of_piFun_star`).  With the
differences at a configuration with values in `G` this gives the same for
`Δ'_𝖺(U) = D^*D + Q'^*𝖺Q'`, for `G'(U) = Δ'_𝖺(U)⁻¹` and for `R(U)` on the torus (Core
`def:operators`(ii), (iii)).  The hypotheses hold at `U = 1`
(`SequenceOperators.hasTransportsIn_one`).

## Main statements

* `SequenceOperators.HasTransportsIn`: the transports in the averages lie in `G`.
* `SequenceOperators.Qpseq_map`: `Q'(U)` commutes with the pointwise real linear maps commuting
  with `Ad(G)`.
* `SequenceOperators.preservesLie_Qpseq`, `SequenceOperators.preservesLie_QpseqStar`,
  `SequenceOperators.preservesLie_DeltaP`, `SequenceOperators.preservesLie_Gp`,
  `SequenceOperators.preservesLie_Rs`: the operators preserve `𝔤`.

## References

* Core `eq:block-average`, `def:operators`(i)–(iii), `def:differences`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages GaugeGroup ConcretePairing CompressedInverse
  MultiscaleAverages RelativeAverage BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

variable {G : GaugeGroup N}

/-- **The multiplication by real weights preserves the `𝔤`-valued functions** (the weights of the
constraint forms, Core `def:operators`(i)). -/
theorem ConcretePairing.preservesLie_mulW (hG : G.LieInput) {ι : Type*} {v : ι → ℂ}
    (hv : ∀ i, star (v i) = v i) : PreservesLie G (mulW (N := N) v) :=
  preservesLie_of_comp_comm hG fun f A ↦ funext fun i ↦ by
    change v i • f (A i) = f (v i • A i)
    rw [← Complex.conj_eq_iff_re.1 (hv i), Complex.coe_smul, Complex.coe_smul, map_smul]

/-- **A block average commutes with the pointwise real linear maps commuting with `Ad(G)`** where
the transports of the block lie in `G` (Core `eq:block-average`): it is a mean, with real weights,
of the `Ad` of the transports. -/
theorem RelativeAverage.blockAvg_map {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {h : ℕ}
    (hT : ∀ x, trans V y h x ∈ G.carrier) {f : Mat →ₗ[ℝ] Mat}
    (hf : ∀ g ∈ G.carrier, ∀ X, f (Ad g X) = Ad g (f X)) (l : Site n → Mat) :
    blockAvg V (fun x ↦ f (l x)) y h = f (blockAvg V l y h) := by
  have e (Z : Mat) :
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • Z = ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • Z := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [blockAvg, blockAvg, e, e, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ (hf _ (hT x) _).symm)

namespace SequenceOperators

/-- **The transports in the averages `Q'` of a sequence lie in `G`** (Core `eq:block-average`,
`def:operators`(i)): those of the averaged configurations `M^i(U)`, `i < j`, in the blocks of the
steps below a point of the layer `Γ_j`.  A transport `V(y, x)` is the mean of the transports along
the paths from `y` to `x`, which lies in `G` only where these are close to each other.  So the
condition is on the size of the plaquettes of `U`, not on its values alone.

It holds at `U = 1` (`hasTransportsIn_one`), wherever the steps of the averaged configurations are
regular (`MultiscaleAverages.IsRegularStep.trans_mem`), and so, on every fixed torus, at `e^{iz}`
for all `𝔤`-valued `z` in a neighbourhood of `0` (`eventually_hasTransportsIn_expField`).  The Bloch
vertices of the operators are derivatives at `z = 0` and see only this neighbourhood. -/
def HasTransportsIn (G : GaugeGroup N) (S : SeqDom) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ b : BPt S, ∀ i < b.1.1, ∀ (y : Site (nn (hS S) S.mT S.k (i + 1))) (x : Pts (hS S)),
    trans (Mpow (hS S) S.mT S.k inN log U i) (up (hS S) S.mT S.k i y) (hS S) x ∈ G.carrier

variable (hG : G.LieInput) {S : SeqDom} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {U : Config N (SequenceAverages.N0 S)}

/-- At the trivial configuration the transports are `1`. -/
theorem hasTransportsIn_one (hlog : log 1 = 0) : HasTransportsIn G S inN log 1 :=
  fun _ i _ y x ↦ by
    rw [Mpow_one hlog]
    exact (trans_oneC (up (hS S) S.mT S.k i y) (hS S) x).symm ▸ G.carrier.one_mem

/-! ### The averages -/

/-- **The composites `Q'_j(U)` commute with the pointwise real linear maps commuting with `Ad(G)`**
(Core `def:relative-average-order`; `RelativeAverage.blockAvg_map`). -/
theorem Qpcomp_map {h m k : ℕ} {U : Config N (nn h m k 0)} {f : Mat →ₗ[ℝ] Mat}
    (hf : ∀ g ∈ G.carrier, ∀ X, f (Ad g X) = Ad g (f X)) (l : Form0 N (nn h m k 0)) :
    ∀ {j : ℕ}, (∀ i < j, ∀ (y : Site (nn h m k (i + 1))) (x : Pts h),
      trans (Mpow h m k inN log U i) (up h m k i y) h x ∈ G.carrier) →
      Qpcomp h m k inN log U j (fun x ↦ f (l x)) = fun y ↦ f (Qpcomp h m k inN log U j l y)
  | 0, _ => rfl
  | j + 1, hT => by
    rw [Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      Qpcomp_map hf l fun i hi ↦ hT i (hi.trans j.lt_succ_self)]
    exact funext fun y ↦ blockAvg_map (hT j j.lt_succ_self y) hf _

/-- **`Q'(U)` commutes with the pointwise real linear maps commuting with `Ad(G)`**, where the
transports lie in `G` (Core `def:operators`(i)). -/
theorem Qpseq_map (hU : HasTransportsIn G S inN log U) {f : Mat →ₗ[ℝ] Mat}
    (hf : ∀ g ∈ G.carrier, ∀ X, f (Ad g X) = Ad g (f X))
    (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log U (fun x ↦ f (l x)) = fun y ↦ f (Qpseq S inN log U l y) :=
  funext fun y ↦ by rw [Qpseq_apply, Qpcomp_map hf l (hU y), Qpseq_apply]

/-- `Q'(U)` commutes with the projection `π` onto `𝔤^c`. -/
theorem Qpseq_piFun [NeZero N] (hU : HasTransportsIn G S inN log U)
    (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log U (piFun hG _ l) = piFun hG (BPt S) (Qpseq S inN log U l) :=
  Qpseq_map hU (f := (piProjL hG).restrictScalars ℝ)
    (fun _ hg X ↦ proj_Ad_of_mem hG hg X) l

/-- `Q'(U)` commutes with the conjugate transpose: `G` is unitary. -/
theorem Qpseq_star (hU : HasTransportsIn G S inN log U) (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log U (star l) = star (Qpseq S inN log U l) :=
  Qpseq_map hU (f := starRealLinear) (fun _ hg X ↦
    SmallFieldDecay.Ad_conjTranspose (G.unitary _ hg) X) l

include hG in
/-- **`Q'(U)` preserves the `𝔤`-valued `0`-forms** (Core `def:operators`(i)). -/
theorem preservesLie_Qpseq [NeZero N] (hU : HasTransportsIn G S inN log U) :
    PreservesLie G (Qpseq S inN log U) :=
  LieSpace.preservesLie_of_piFun_star hG (Qpseq_piFun hG hU) (Qpseq_star hU)

include hG in
/-- **`Q'(U)^*` preserves the `𝔤`-valued functions** (Core `def:operators`(iii)): `π` is symmetric
for the pairings and the conjugation real, so the transpose commutes with both as `Q'(U)` does. -/
theorem preservesLie_QpseqStar [NeZero N] (hU : HasTransportsIn G S inN log U) :
    PreservesLie G (QpseqStar S inN log U) :=
  LieSpace.preservesLie_of_piFun_star hG
    (transpose_map_of_symm _ (CriticalSequence.piFun_symm hG _) (CriticalSequence.piFun_symm hG _)
      (Qpseq_piFun hG hU))
    (transpose_star _ (pairForm0_star_star _) (pairB_star_star S) (Qpseq_star hU))

/-! ### The differences and the operators -/

include hG in
/-- **`D_U` preserves the `𝔤`-valued forms** at a configuration with values in `G` and a real
spacing (Core `def:differences`(i); `MultiscaleAverages.D0L_mem_lie`), read through the
currying. -/
theorem preservesLie_D0L {n : ℕ} [NeZero n] {V : Config N n} (hV : LatticeKappa.IsGField G V)
    (a : ℝ) : PreservesLie G ((curryF n).symm.toLinearMap ∘ₗ D0L (a : ℂ) V) :=
  preservesLie_iff.2 fun _ hl b ↦ D0L_mem_lie hG hV a hl b.1 b.2

include hG in
/-- **`D^*_U` preserves the `𝔤`-valued forms** at a configuration with values in `G` and a real
spacing (Core `def:differences`(i); `Ds1L_mem_lie`), read through the currying. -/
theorem preservesLie_Ds1L {n : ℕ} [NeZero n] {V : Config N n} (hV : LatticeKappa.IsGField G V)
    (a : ℝ) : PreservesLie G (Ds1L (a : ℂ) V ∘ₗ (curryF n).toLinearMap) :=
  preservesLie_iff.2 fun _ hA x ↦ WilsonLoop.Ds1L_mem_lie hG hV a (fun μ y ↦ hA (μ, y)) x

include hG in
/-- **`Q'^*𝖺Q'` preserves the `𝔤`-valued `0`-forms** (Core `def:operators`(i)): the weights
`𝖺_{j(y)} a_y^{-2}` are real. -/
theorem preservesLie_constraintOp0 [NeZero N] (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    PreservesLie G (constraintOp0 S inN log U aa) :=
  (preservesLie_QpseqStar hG hU).comp <|
    (ConcretePairing.preservesLie_mulW hG fun _ ↦ by simp).comp (preservesLie_Qpseq hG hU)

include hG in
/-- **`Δ'_𝖺(U) = D^*D + Q'^*𝖺Q'` preserves the `𝔤`-valued `0`-forms** (Core `def:operators`(ii)). -/
theorem preservesLie_DeltaP [NeZero N] (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) : PreservesLie G (DeltaP S inN log U aa) :=
  ((preservesLie_Ds1L hG hV _).comp (preservesLie_D0L hG hV _)).add hG
    (preservesLie_constraintOp0 hG hU aa)

/-- **`G'(U) = Δ'_𝖺(U)⁻¹` preserves the `𝔤`-valued `0`-forms** on the torus (Core
`def:operators`(ii); `PreservesLie.cinv_piFun`). -/
theorem preservesLie_Gp [NeZero N] (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    PreservesLie G (Gp S hG inN log U aa Set.univ) := by
  rw [Gp, piF0_univ_eq_piFun]
  exact (preservesLie_DeltaP hG hV hU aa).cinv_piFun hG

/-- **`R(U)` preserves the `𝔤`-valued `0`-forms** on the torus (Core `def:operators`(iii);
`PreservesLie.rop`). -/
theorem preservesLie_Rs [NeZero N] (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    PreservesLie G (Rs S hG inN log U aa Set.univ) := by
  rw [Rs, piF0_univ_eq_piFun]
  exact (preservesLie_Gp hG hV hU aa).rop hG (preservesLie_Qpseq hG hU)
    (preservesLie_QpseqStar hG hU)

end SequenceOperators

end CoreLean
