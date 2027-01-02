import OMAReductions.R_oeis_a339247_R1_H1_R1_H2_R1

set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_oeis_a339247_R1_H1_R1_H2_R1.H1 := by
  intro q hlo hhi hq hmod h13
  interval_cases q
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 301) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 302) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 303) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 304) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 305) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 306) hq
  · exact ⟨1433, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 308) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 309) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 310) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 312) hq
  · exact ⟨3469, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 314) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 315) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 316) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 318) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 319) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 320) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 321) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 322) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 323) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 324) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 325) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 326) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 327) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 328) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 329) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 330) hq
  · exact ⟨3433, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 332) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 333) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 334) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 335) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 336) hq
  · exact ⟨1373, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 338) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 339) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 340) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 341) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 342) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 343) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 344) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 345) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 346) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 348) hq
  · exact ⟨32069, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 350) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 351) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 352) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 354) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 355) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 356) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 357) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 358) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 360) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 361) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 362) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 363) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 364) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 365) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 366) hq
  · exact ⟨3361, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 368) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 369) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 370) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 371) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 372) hq
  · exact ⟨1301, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 374) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 375) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 376) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 377) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 378) hq
  · exact ⟨1289, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 380) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 381) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 382) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 384) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 385) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 386) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 387) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 388) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 390) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 391) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 392) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 393) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 394) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 395) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 396) hq
  · exact ⟨3301, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 398) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 399) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 400) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 402) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 403) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 404) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 405) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 406) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 407) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 408) hq
  · exact ⟨1229, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 410) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 411) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 412) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 413) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 414) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 415) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 416) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 417) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 418) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 420) hq
  · exact ⟨3253, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 422) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 423) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 424) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 425) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 426) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 427) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 428) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 429) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 430) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 432) hq
  · exact ⟨1181, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 434) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 435) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 436) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 437) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 438) hq
  · exact ⟨3217, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 440) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 441) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 442) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 444) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 445) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 446) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 447) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 448) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 450) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 451) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 452) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 453) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 454) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 455) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 456) hq
  · exact ⟨3181, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 458) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 459) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 460) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 462) hq
  · exact ⟨3169, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 464) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 465) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 466) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 468) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 469) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 470) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 471) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 472) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 473) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 474) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 475) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 476) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 477) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 478) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 480) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 481) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 482) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 483) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 484) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 485) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 486) hq
  · exact ⟨3121, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 488) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 489) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 490) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 492) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 493) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 494) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 495) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 496) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 497) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 498) hq
  · exact ⟨1049, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 500) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 501) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 502) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 504) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 505) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 506) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 507) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 508) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 510) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 511) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 512) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 513) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 514) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 515) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 516) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 517) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 518) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 519) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 520) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 522) hq
  · exact ⟨3049, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 524) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 525) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 526) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 527) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 528) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 529) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 530) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 531) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 532) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 533) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 534) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 535) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 536) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 537) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 538) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 539) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 540) hq
  · exact ⟨7109, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 542) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 543) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 544) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 545) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 546) hq
  · exact ⟨3001, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 548) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 549) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 550) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 551) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 552) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 553) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 554) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 555) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 556) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 558) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 559) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 560) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 561) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 562) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 564) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 565) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 566) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 567) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 568) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 570) hq
  · exact ⟨2953, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 572) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 573) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 574) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 575) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 576) hq
  · exact ⟨64381, by norm_num, by decide⟩
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 578) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 579) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 580) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 581) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 582) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 583) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 584) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 585) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 586) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 588) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 589) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 590) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 591) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 592) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 594) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 595) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 596) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 597) hq
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 598) hq
  · omega
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 600) hq
