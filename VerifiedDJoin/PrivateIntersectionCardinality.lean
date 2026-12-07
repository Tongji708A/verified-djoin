import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# Commutative Blinded PSI and Secret Dummy-Padding Cancellation (DJoin)

Blinded private-set intersection multiplies a hashed key by each party's secret
exponent. In a commutative ring those multiplications commute, so both parties
arrive at the same blinded token for an equal key.

Secret dummy pads added by each party before encrypted comparison cancel when
both pads are subtracted, leaving the true join count plus Laplace noise.
-/

namespace VerifiedDJoin.PrivateIntersectionCardinality

/-- Exponent blinding commutes: `kA * (kB * x) = kB * (kA * x)`, the ring model
of `((H(x)) ^ kB) ^ kA = ((H(x)) ^ kA) ^ kB` on equal keys. -/
theorem commutative_exponent_blinding_matches_on_equal_keys
    {R : Type*} [CommRing R] (kA kB x : R) :
    kA * (kB * x) = kB * (kA * x) := by
  ring

/-- After both secret dummy pads are subtracted from the encrypted sum, only the
true join cardinality and the Laplace noise remain. -/
theorem secret_dummy_matches_cancel_after_encrypted_subtraction
    (trueJoin padA padB lapNoise : ℤ) :
    ((trueJoin + padA + padB) + lapNoise) - padA - padB = trueJoin + lapNoise := by
  ring

/-- Adding the two secret pads in either order yields the same encrypted sum,
so cancellation does not depend on which party padded first. -/
theorem secret_dummy_pad_order_preserves_encrypted_sum
    (trueJoin padA padB lapNoise : ℤ) :
    (trueJoin + padA + padB) + lapNoise = (trueJoin + padB + padA) + lapNoise := by
  ring

end VerifiedDJoin.PrivateIntersectionCardinality
