module

public import CoreLean.WalkFamilies
public import CoreLean.RetainedPairGeometry

@[expose] public section

/-! # The local domains of the §11 walk families

BALABAN_CORE.tex (`2c432bb53cdf`). Each family is defined by smallness on a cube (`def:walk-cubes`(iv)) with a
threshold, and, for the quadruples, by a bound on the second entry; the thresholds are the numbers of the lemmata
which introduce the families, here parameters. That each family is a family of local domains (`IsLocalDomains`) is
part of those lemmata.

* `smallCfg`: the configuration `𝐔` is small on a set `Q` of sites with the numbers `(α, α₁)` at the scale `j`;
* `QSmall c m`: small on `□̃^m` with `α + α₁ < c` in the unit of the scale of `□`;
* `Qw` (l. 9807, `c_w`), `Qu` (`lem:local-units`, `c_cube`), `Qv` (`lem:vertex-walks`, `γ`, `β`), `QY`
  (`lem:block-extension`, `c_E`, `R_X`), `QX` (`cor:landau-block-inverse`), `QGam` and `QGam'`
  (`def:unit-walks`(i), (ii)), `QGamX` (`lem:unit-second-entry`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (G : GaugeGroup N)

/-- **The configuration `𝐔` is small on `Q`** with the numbers `(α, α₁)` at the scale `j` (`def:walk-cubes`(iv)):
`𝐔 = e^{ia₀A''}U` on the bonds of `Q` with a gauge field `U`, and `SmallWith` holds (`A''` written as its exponent
`a₀A''`). -/
def smallCfg (j : ℕ) (Q : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ) :
    Prop :=
  ∃ (U0 : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)),
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) ∧
    RetainedUnit.SmallWith G S j Q U0 B α α₁

/-- **Small on `□̃^m`** with `α + α₁ < c`, in the unit `a_j` of the scale `j` of `□`. -/
def QSmall (c : ℝ) (m : ℕ) (q : Cube S hM hR) : Set (Quad S N) :=
  {Φ | ∃ α α₁, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c ∧ smallCfg G q.1 (enl q m) Φ.U α α₁}

/-- **`𝔔_w`** (l. 9807): `𝔔_w(□, 0)` small on `□̃⁹` with `α + α₁ < c_w`; all quadruples for `r ≥ 1`. -/
def Qw (cw : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then QSmall G cw 9 q else Set.univ

/-- **`𝔔_u`** (`lem:local-units`): `𝔔_u(□, 0)` small on `□̃⁹` with `α + α₁ < c_cube`. -/
def Qu (ccube : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then QSmall G ccube 9 q else Set.univ

/-- The sup norm of a family of matrices over the sites of a set (`0` for the empty set). -/
def supOn {ι : Type*} (f : ι → Site (SequenceAverages.N0 S) → Mat) (Q : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  sSup {t | ∃ i x, x ∈ Q ∧ t = ‖f i x‖}

/-- **`𝔔^γ_v`** (`lem:vertex-walks`): the quadruples with `(𝐔, 0) ∈ 𝔔_u(□)` and
`a_j²(‖K‖_{∞,□̃⁹} + [K]_{β;□̃⁹}) + a_j²(‖ψ‖_{∞,□̃⁹} + [ψ]_{β;□̃⁹}) + a_j³‖p‖_{∞,□̃⁹} < γ`, the Hölder numbers at the
scale `j` with the transports of `𝐔` over the pairs of sites of `□̃⁹`. -/
def Qv (ccube γ β : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then
    {Φ | Φ ∈ QSmall G ccube 9 q ∧
      sp S.L S.k q.1 ^ 2 * (supOn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (enl q 9) +
          RetainedSmallField.holderNormOn S.L q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2)
            (fun _ x x' => x ∈ enl q 9 ∧ x' ∈ enl q 9)) +
        sp S.L S.k q.1 ^ 2 * (supOn (fun _ : Unit => Φ.ψ) (enl q 9) +
          RetainedSmallField.holderNormOn S.L q.1 Φ.U β (fun _ : Unit => Φ.ψ)
            (fun _ x x' => x ∈ enl q 9 ∧ x' ∈ enl q 9)) +
        sp S.L S.k q.1 ^ 3 * supOn Φ.p (enl q 9) < γ}
  else Set.univ

/-- **`𝔔_Y`** (`lem:block-extension`): `𝔔_Y(□, 0)` = the pairs of `𝔔_u(□)` small on `□̃⁹` with `α + α₁ < c_E`;
`𝔔_Y(□, R_X)` = small on `□̃^{R_X+9}` with `α + α₁ < c_E`; all pairs for the other radii. -/
def QY (ccube cE : ℝ) (RX : ℕ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then QSmall G ccube 9 q ∩ QSmall G cE 9 q
  else if r = RX then QSmall G cE (RX + 9) q else Set.univ

/-- **`𝔔_X`** (`cor:landau-block-inverse`): the quadruples whose configuration lies in `𝔔_Y(□, r)` and which lie in
`𝔔^γ_v(□)` if `r = 0`. -/
def QX (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  QY G ccube cE RX q r ∩ (if r = 0 then Qv G ccube γ β q 0 else Set.univ)

/-- **`𝔔_Γ`** (`def:unit-walks`(i)): `𝔔_Γ(□, 0)` = the pairs of `𝔔_Y(□, 0)` with `α + α₁ < c_Γ`, and
`𝔔_Γ(□, r) = 𝔔_Y(□, r)` for `r ≥ 1`. -/
def QGam (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then QY G ccube cE RX q 0 ∩ QSmall G cGam 9 q else QY G ccube cE RX q r

/-- **`𝔔'_Γ(c'_Γ)`** (`def:unit-walks`(ii)): `𝔔_Γ` except at `(□, R_W)` with `□ ∈ 𝒟_n`, where it is "small on
`□̃^{R_W+9}`, in the unit `a_n`, with `α + α₁ < c'_Γ`". -/
def QGam' (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' : ℝ) :
    DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = RW ∧ (q.1 : ℕ) = n then QSmall G cGam' (RW + 9) q else QGam G ccube cE RX cGam q r

/-- **`𝔔_{ΓX}`** (`lem:unit-second-entry`): the quadruples whose configuration lies in `𝔔'_Γ(□, r)` and which lie in
`𝔔^γ_v(□)` if `r = 0`. -/
def QGamX (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' γ β : ℝ) :
    DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  QGam' G ccube cE RX cGam RW n cGam' q r ∩ (if r = 0 then Qv G ccube γ β q 0 else Set.univ)

end WalkFamilies
end CoreLean

end
