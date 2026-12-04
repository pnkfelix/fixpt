//! Integers of up to 128 bits boxed and unboxed with no `BigInt`
//! (`num::store_i128`, `num::bignum_i128`, `num::bignum_low_64`): the same
//! objects and values `N`'s general path makes and reads, at each edge.

use fixpt_heap::Heap;
use fixpt_runtime::num::{bignum_i128, bignum_low_64, store_i128, N};
use num_bigint::BigInt;

fn edges() -> Vec<i128> {
    let mut xs = vec![0, 1, -1, i128::MAX, i128::MIN, i128::MIN + 1];
    for b in [59, 60, 61, 62, 63, 64, 65, 126, 127] {
        let p = 1i128.checked_shl(b).unwrap_or(i128::MAX);
        let m = p.wrapping_neg();
        xs.extend([p.wrapping_sub(1), p, p.wrapping_add(1), m, m.wrapping_sub(1), m.wrapping_add(1)]);
    }
    xs.extend([i128::from(i64::MAX), i128::from(i64::MIN), i128::from(u64::MAX), -i128::from(u64::MAX)]);
    xs
}

#[test]
fn the_direct_paths_agree_with_bigint_s() {
    let mut h = Heap::new();
    let two64 = BigInt::from(1u8) << 64;
    for x in edges() {
        let fast = store_i128(&mut h, x);
        let slow = N::big(BigInt::from(x)).store(&mut h);
        assert_eq!(fast.is_fixnum(), slow.is_fixnum(), "{x}");
        let back = N::load(&h, fast).and_then(|n| n.to_bigint()).expect("an integer");
        assert_eq!(back, BigInt::from(x), "{x} stored");
        if !fast.is_fixnum() {
            assert_eq!(bignum_i128(&h, fast), Some(x), "{x} read");
            assert_eq!(bignum_i128(&h, slow), Some(x), "{x} read, made by BigInt");
            let low = u64::try_from(((BigInt::from(x) % &two64) + &two64) % &two64).unwrap();
            assert_eq!(bignum_low_64(&h, fast), Some(low), "{x}'s low bits");
        }
    }
    // Past 128 bits: no i128, its low bits still.
    let big: BigInt = (BigInt::from(1u8) << 200usize) - BigInt::from(5u8);
    for b in [big.clone(), -big] {
        let v = N::big(b.clone()).store(&mut h);
        assert_eq!(bignum_i128(&h, v), None);
        let low = u64::try_from(((&b % &two64) + &two64) % &two64).unwrap();
        assert_eq!(bignum_low_64(&h, v), Some(low));
    }
}
