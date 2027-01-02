import OMAReductions.R_oeis_a216495_R1_H1_R1_H2_R1

set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_oeis_a216495_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp h37
  interval_cases p
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 301) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 302) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 303) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 304) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 305) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 306) hp
  · exact ⟨hp, 78, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 308) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 309) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 310) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 312) hp
  · exact ⟨hp, 36, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 314) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 315) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 316) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 318) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 319) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 320) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 321) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 322) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 323) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 324) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 325) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 326) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 327) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 328) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 329) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 330) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 332) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 333) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 334) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 335) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 336) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 338) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 339) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 340) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 341) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 342) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 343) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 344) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 345) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 346) hp
  · exact ⟨hp, 54, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 348) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 350) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 351) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 352) hp
  · exact ⟨hp, 36, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 354) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 355) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 356) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 357) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 358) hp
  · exact ⟨hp, 6, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 360) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 361) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 362) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 363) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 364) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 365) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 366) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 368) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 369) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 370) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 371) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 372) hp
  · exact ⟨hp, 66, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 374) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 375) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 376) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 377) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 378) hp
  · exact ⟨hp, 6, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 380) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 381) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 382) hp
  · exact ⟨hp, 36, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 384) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 385) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 386) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 387) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 388) hp
  · exact ⟨hp, 36, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 390) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 391) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 392) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 393) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 394) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 395) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 396) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 398) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 399) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 400) hp
  · exact ⟨hp, 42, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 402) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 403) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 404) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 405) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 406) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 407) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 408) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 410) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 411) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 412) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 413) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 414) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 415) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 416) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 417) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 418) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 420) hp
  · exact ⟨hp, 12, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 422) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 423) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 424) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 425) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 426) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 427) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 428) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 429) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 430) hp
  · exact ⟨hp, 42, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 432) hp
  · exact ⟨hp, 12, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 434) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 435) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 436) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 437) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 438) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 440) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 441) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 442) hp
  · exact ⟨hp, 12, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 444) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 445) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 446) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 447) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 448) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 450) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 451) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 452) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 453) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 454) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 455) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 456) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 458) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 459) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 460) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 462) hp
  · exact ⟨hp, 42, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 464) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 465) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 466) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 468) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 469) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 470) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 471) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 472) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 473) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 474) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 475) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 476) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 477) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 478) hp
  · exact ⟨hp, 18, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 480) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 481) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 482) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 483) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 484) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 485) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 486) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 488) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 489) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 490) hp
  · exact ⟨hp, 12, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 492) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 493) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 494) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 495) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 496) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 497) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 498) hp
  · exact ⟨hp, 60, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 500) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 501) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 502) hp
  · exact ⟨hp, 12, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 504) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 505) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 506) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 507) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 508) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 510) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 511) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 512) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 513) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 514) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 515) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 516) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 517) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 518) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 519) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 520) hp
  · exact ⟨hp, 30, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 522) hp
  · exact ⟨hp, 126, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 524) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 525) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 526) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 527) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 528) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 529) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 530) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 531) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 532) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 533) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 534) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 535) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 536) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 537) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 538) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 539) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 540) hp
  · exact ⟨hp, 42, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 542) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 543) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 544) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 545) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 546) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 548) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 549) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 550) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 551) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 552) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 553) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 554) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 555) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 556) hp
  · exact ⟨hp, 48, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 558) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 559) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 560) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 561) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 562) hp
  · exact ⟨hp, 42, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 564) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 565) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 566) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 567) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 568) hp
  · exact ⟨hp, 6, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 570) hp
  · exact ⟨hp, 24, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 572) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 573) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 574) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 575) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 576) hp
  · exact ⟨hp, 78, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 578) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 579) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 580) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 581) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 582) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 583) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 584) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 585) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 586) hp
  · exact ⟨hp, 78, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 588) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 589) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 590) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 591) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 592) hp
  · exact ⟨hp, 36, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 594) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 595) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 596) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 597) hp
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 598) hp
  · exact ⟨hp, 6, by omega, by norm_num, by norm_num⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 600) hp
